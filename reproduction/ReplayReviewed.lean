import Lean.Replay
import Lean.Environment
import Lean.Util.FoldConsts

/-! Kernel replay utility, kept outside the proof import graph.
Load the ordinary Mathlib environment, replay the extra project declarations
from their object files, and check the named root was absent before replay. -/
open Lean

def normalName := `GaussianFoundations.Statement.IdelicRiemannHypothesis._proof_1
def powerName := `GaussianFoundations.Orbits.exists_pow
def flowModule := `GaussianModel.Foundations.Flow.Defs

def isolated (base : Kernel.Environment) (batch : Std.HashMap Name ConstantInfo) : IO NameSet := do
  let (contracts,_) ← readModuleData (← findOLean `AuxContracts)
  unless (contracts.imports.toList.map (·.module) |>.filter (· != `Init)) == [flowModule] do
    throw (IO.userError "Contract import drift")
  let (flow,_) ← readModuleData (← findOLean flowModule)
  unless (flow.imports.toList.map (·.module) |>.filter (· != `Init)) == [`Mathlib] do
    throw (IO.userError "Flow import drift")
  let mut fb : Std.HashMap Name ConstantInfo := {}
  for c in flow.constants do
    if let .axiomInfo _ := c then throw (IO.userError "Flow contains axiom")
    fb := fb.insert c.name c
  let withFlow ← base.replay fb
  for (n,expected,clean) in [(normalName, `HPReview.Normality, base),
                              (powerName, `HPReview.PositivePower, withFlow)] do
    let some c := batch[n]? | throw (IO.userError s!"Missing {n}")
    let .thmInfo _ := c | throw (IO.userError s!"Not a theorem: {n}")
    let some want := contracts.constants.find? (·.name == expected)
      | throw (IO.userError "Missing comparison type")
    let .defnInfo spec := want | throw (IO.userError "Expected a definition")
    if (clean.find? n).isSome || (clean.find? expected).isSome then
      throw (IO.userError "Test preloaded")
    unless c.levelParams.isEmpty && spec.levelParams.isEmpty && spec.type == mkSort .zero do
      throw (IO.userError "Contract universe mismatch")
    let checked ← clean.replay (({} : Std.HashMap Name ConstantInfo).insert n c)
    unless (checked.find? n) == some c do throw (IO.userError "Isolated replay mismatch")
    let contractEnv ← clean.replay (({} : Std.HashMap Name ConstantInfo).insert expected want)
    unless Kernel.isDefEqGuarded (Environment.ofKernelEnv contractEnv) {} c.type spec.value do
      throw (IO.userError s!"Contract mismatch {n}")
    IO.println s!"Isolated replay OK: {n} matches {expected}"
    (← IO.getStdout).flush
  return (({} : NameSet).insert normalName).insert powerName

def projectModule (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "HPGen" || s.startsWith "Gln" || s.startsWith "GaussianModel."

/-- Inspect actual dependencies, including theorem bodies, after replay. -/
def audit (env : Kernel.Environment) (goal : Name) (certified : NameSet) : IO Unit := do
  let mut todo := [goal]
  let mut seen : Std.HashSet Name := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if (n.toString.contains "RiemannHypothesis" && !(n == normalName && certified.contains n)) ||
        n == `GaussianFoundations.WeilBound.zeta then
      throw <| IO.userError s!"Unexpected zero-location dependency {n}"
    let some ci := env.find? n | throw <| IO.userError s!"Unknown constant {n}"
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      axs := axs.insert n
    for m in ci.getUsedConstantsAsSet do
      if !seen.contains m then todo := m :: todo
  for name in [normalName,powerName] do
    unless seen.contains name && certified.contains name do throw (IO.userError s!"Review drift {name}")
  IO.println s!"Dependency walk: {seen.size} declarations, axioms {axs.toList}, no direct RH theorem"
  IO.println s!"Uses upstream WeilBound proposition: {seen.contains `GaussianFoundations.WeilBound}"

def main (args : List String) : IO Unit := do
  let [root, target] := args | throw <| IO.userError "Expected module and theorem"
  initSearchPath (← findSysroot)
  let mut pending : List Name := [root.toName]
  let mut visited : NameSet := {}
  let mut deps : Array Import := #[]
  let mut variants : Array ConstantInfo := #[]
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut skip := 0
  let mut count := 0
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if visited.contains n then continue
    visited := visited.insert n
    let (m,_) ← readModuleData (← findOLean n)
    if m.isModule then throw <| IO.userError s!"Multi-part module requires separate replay: {n}"
    count := count + 1
    for i in m.imports do
      if projectModule i.module then
        pending := i.module :: pending
      else
        if !deps.any (·.module == i.module) then deps := deps.push i
    for ci in m.constants do
      if ci.isUnsafe || ci.isPartial then skip := skip + 1
      if let .axiomInfo _ := ci then throw <| IO.userError s!"New axiom: {ci.name}"
      if let some prev := batch[ci.name]? then
        if prev != ci then
          let .thmInfo x := prev | throw (IO.userError s!"Conflict {ci.name}")
          let .thmInfo y := ci | throw (IO.userError s!"Conflict {ci.name}")
          unless x.type == y.type && x.levelParams == y.levelParams && x.all == y.all do
            throw (IO.userError s!"Statement conflict {ci.name}")
          IO.println s!"Alternate proof {ci.name} in {n}, replaying both"
          variants := variants.push prev
      batch := batch.insert ci.name ci
  IO.println s!"Root {root}, {count} modules, {batch.size} declarations, {skip} unsafe/partial auxiliary entries skipped by Lean replay"
  let env ← importModules deps {}
  let certified ← isolated env.toKernelEnv batch
  let goal := target.toName
  if env.contains goal then throw <| IO.userError "The named target is already imported"
  for ci in variants do
    let alternate ← env.toKernelEnv.replay (batch.insert ci.name ci)
    unless (alternate.find? ci.name) == some ci do
      throw (IO.userError s!"Alternate failed {ci.name}")
    IO.println s!"Accepted alternate proof of {ci.name}"
    (← IO.getStdout).flush
  let verified ← env.toKernelEnv.replay batch
  unless (verified.find? goal).isSome do throw <| IO.userError "Target did not replay"
  IO.println s!"Kernel replay accepted {target}"
  audit verified goal certified



