import HPGenResponse
import HPGenLaplacePos
import HPGenDecay
import HPGenFredholm
import HPGenBridgeRat

/-! The real prime-window bound is the sole estimate argument. The
physical two-column response, the entire real-axis kernel and the total
atomic mass are theorems, not arguments of the final implication. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Complex
namespace HPGen
open HPGen.Bound Moment Laplace

def PrimeBudget : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (f : ℝ → ℝ) (Y C : ℝ), RealWindow f d Y C

def Conclusion : Prop :=
  Joint xiL ∧ Spectral xiL xiM ∧
  ∃ f : Fact (liftL xiL).PosSemidef,
    letI : Fact (liftL xiL).PosSemidef := f
    FullReadout (vec xiL) ∧ Counted.Realization (vec xiL) ∧
    HasSum (wt (vec xiL)) (‖vec xiL 0‖^2 / 2) ∧
    Dense (Submodule.span ℂ (Set.range (atomVec (vec xiL))) : Set (Space xiL)) ∧
    (∀ z : ℂ, graphDet (vec xiL) z = centerXi (I*z) / centerXi 0) ∧
    Counted.ExactInverse (vec xiL) ∧ Counted.FullSpectrum (vec xiL)

/-- All analytic facts about the real axis, using the actual reflected wave. -/
def axisFromClosure (hq : Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half))) :
    Axis xiM xiL :=
  xiAxis center_pos (xiDecay physical hq center_pos center_step_le)

theorem fromClosure (hq : Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half))) :
    Conclusion := by
  let a := axisFromClosure hq
  have hj := theta_joint a hq probe_gram physical.columns
  let inst : Fact (liftL xiL).PosSemidef := ⟨hj.operator a.symm⟩
  have hi := Counted.exactInverse a
  have hf (z : ℂ) (hn : z.re ≠ 0) := centerXi_ne_off_axis (vec_fits a.law) vec_total (vec_cont a.cont)
    (vec_lim a.vanish) (vec_fits a.law).zero_value (centerXi_tail a.der) hn
  exact ⟨hj,a.spectral hj,inst,a.full,Counted.realize a,a.total_mass,
    a.eigenvectors_total,a.det₂_full,hi,hi.full hf⟩

theorem fromPrimeBudget (h : PrimeBudget) : Conclusion := fromClosure (real_dense h)

namespace Bound
variable {G : Type} [CommGroup G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] {M : Measure G} {pos : G → ℝ}

theorem WeilInput.complete
    {V Ω : Type} [CommGroup Ω] [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [IsTopologicalGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
    {pn : V → ℕ} {p : V → G}
    (w : WeilInput M pos pn p) (A : Coordinates M μ pos pn p) : Conclusion :=
  fromClosure (w.closure A).1

theorem rationalComplete [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [IsMulLeftInvariant M] {sec : ℝ → G} {p : RatPlace → G}
    (h : HeightSplit pos sec) (hM : MeasurePreserving pos M volume)
    (hp : ∀ v, pos (p v) = Real.log (v.asIdeal.absNorm : ℝ))
    (w : WeilInput M pos (fun v : RatFirst => v.val.asIdeal.absNorm) (fun v => p v.val)) :
    Conclusion :=
  fromClosure (rationalClosure h hM hp w).1

end Bound
#print axioms axisFromClosure
#print axioms fromClosure
#print axioms fromPrimeBudget
#print axioms Bound.WeilInput.complete
#print axioms Bound.rationalComplete
end HPGen

