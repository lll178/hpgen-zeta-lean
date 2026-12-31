import GaussianModel.Foundations.Hecke.Defs
import HPGenBridgeRat

/-! Integration unit for constantterm/gln at
9924a353b78b2920c20fdf585ae0e302d6206451.
Compile in a single Lean + Mathlib environment with the upstream closure.
This file is external to the standalone Mathlib test suite. -/

noncomputable section
open GaussianFoundations GaussianFoundations.Ideles MeasureTheory
open HPGen.Bound HPGen.Moment
namespace HPGen.Gln

theorem input (w : WeilBound ℚ) : WeilInput (volume : Measure (Class ℚ)) pos
    (fun v : RatFirst => v.val.asIdeal.absNorm)
    (fun v => primeClass v.val) :=
  w

theorem height (K : Type) [Field K] [NumberField K] [Facts K] :
    HeightSplit (pos (K := K)) (real K) where
  add := pos_mul
  mul := real_add
  read := pos_real
  cont := continuous_pos
  contSec := continuous_real
  compact := fun hs => Facts.isCompact_preimage_pos hs

theorem closure (f : Facts ℚ) (w : WeilBound ℚ) :
    Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half)) ∧
    ∀ n, sourceMoment n ∈ (Submodule.span ℂ (Set.range delays)).topologicalClosure :=
  letI := f
  rationalClosure (height ℚ) Facts.measurePreserving_pos pos_primeClass (input w)

#print axioms HPGen.Gln.input
#print axioms HPGen.Gln.height
#print axioms HPGen.Gln.closure
end HPGen.Gln

