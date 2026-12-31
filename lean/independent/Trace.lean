import Lean

/- Re-read transitive dependencies of the supplemental tests from the
real imported proof terms. This program belongs only to the audit. -/
open Lean
def checkRoot (env : Kernel.Environment) (root : Name)
    (required forbidden : List Name) : IO Unit := do
  let mut pending := [root]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw (IO.userError s!"Unknown constant {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Unsafe/partial {n}")
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"Unexpected axiom {n}")
      axioms := axioms.insert n
    for c in ci.getUsedConstantsAsSet do
      if !seen.contains c then pending := c :: pending
  for n in required do
    unless seen.contains n do throw (IO.userError s!"{root} missing expected {n}")
  for n in forbidden do
    if seen.contains n then throw (IO.userError s!"{root} unexpectedly reaches {n}")
  IO.println s!"{root} verified, {seen.size} declarations, axioms {axioms.toList}"
  IO.println s!"  reached: {required}"
  IO.println s!"  absent: {forbidden}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Early}, {module := `Probe}] {}
    (trustLevel := 0) (loadExts := false) (level := .private)
  let base := env.toKernelEnv
  let up := `GaussianFoundations.Join.weilBound
  let localRH := `HPGen.zeta_critical_all
  let critical := `HPGen.centerXi_ne_off_axis
  let upstreamRH := [`GaussianFoundations.WeilBound.zeta, `GaussianFoundations.WeilBound.dirichlet,
    `GaussianFoundations.WeilBound.riemannHypothesis]
  let viaAssembly := [`HPGen.Gln.assembled, `HPGen.Counted.B, `HPGen.Counted.exactInverse,
      `HPGen.Spectral, `HPGen.fromClosure]
  let viaOperator := [`HPGen.G, `HPGen.pencil_invertible, `HPGen.xiL, `HPGen.theta_joint,
    localRH, critical]
  checkRoot base up [`GaussianFoundations.Theta.weilBound, `GaussianFoundations.codesGiveWeil]
    ([`RiemannHypothesis, `riemannZeta, `completedRiemannZeta, `completedRiemannZeta₀] ++
     upstreamRH ++ viaOperator ++ viaAssembly)
  checkRoot base `HPIndependent.viaDensity [`HPGen.Laplace.center_eq,
    `HPIndependent.sourceFree, `HPGen.Moment.delays]
    ([up, `HPGen.Gln.actualClosure] ++ upstreamRH ++ viaAssembly ++ viaOperator)
  checkRoot base `HPIndependent.early [up, `HPGen.Gln.actualClosure, `HPIndependent.viaDensity]
    (upstreamRH ++ viaAssembly ++ viaOperator)
  checkRoot base `HPIndependent.viaGram ([up, `HPGen.Gln.actualClosure] ++ viaOperator)
    (upstreamRH ++ viaAssembly)
  checkRoot base `HPIndependent.projection [up, `HPGen.Gln.assembled, `RiemannHypothesis] upstreamRH
  checkRoot base `HPGen.Counted.exactInverse [critical, `HPGen.xi_log_readout]
    (up :: localRH :: upstreamRH)
  checkRoot base `HPGen.Axis.det₂_full [critical, `HPGen.xi_log_readout]
    (up :: localRH :: upstreamRH)

