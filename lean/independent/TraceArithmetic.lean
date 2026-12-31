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
  let env ← importModules #[{module := `Arithmetic}] {}
    (trustLevel := 0) (loadExts := false) (level := .private)
  let base := env.toKernelEnv
  let zeroFacts := [`GaussianFoundations.Join.weilBound, `RiemannHypothesis,
    `HPGen.Gln.assembled, `HPGen.Spectral, `HPGen.centerXi_ne_off_axis, `HPGen.Gln.actualClosure]
  let zetaAPI := [`riemannZeta, `completedRiemannZeta, `completedRiemannZeta₀, `HPGen.xiL,
    `HPGen.centerXi, `HPGen.xiM, `HPGen.Series.xiCoeff, `HPGen.NontrivialZero]
  let arithmetic := [`HPIndependent.sourceF, `HPIndependent.sourceM,
    `HPGen.Laplace.Q, `HPGen.Bound.source, `HPGen.Bound.logTotal]
  checkRoot base `HPIndependent.arithmeticB
    ([`HPGen.Counted.B, `HPGen.G, `HPGen.readoutMass, `HPIndependent.sourceL] ++ arithmetic)
    (zeroFacts ++ zetaAPI)
  checkRoot base `HPIndependent.sourceL_eq
    ([`HPGen.xiL, `HPGen.Laplace.center_eq] ++ arithmetic) zeroFacts
  checkRoot base `HPIndependent.sourceModel
    [`HPGen.Gln.assembled, `HPIndependent.sourceL_eq, `HPGen.Counted.FullSpectrum] []

