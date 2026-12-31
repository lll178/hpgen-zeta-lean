import HPGenMain
import HPGenRank

/-! One theorem with all inputs visible. The diagonal operator is defined
from the resolvent weights, not from zeros. The mass lower bound is used
only in the final implication for the regularized determinant. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Complex
namespace HPGen
open HPGen.Bound HPGen.Moment

namespace Counted
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- In this basis the regularized determinant is the product of
(1 - z b_i) exp(z b_i) for the diagonal entries of the compact inverse. -/
def Realization (v : ℝ → E) : Prop :=
  IsSelfAdjoint (B v) ∧
  (∀ t : ℝ, Module.finrank ℂ (block v t) =
    analyticOrderNatAt riemannZeta (1/2 + t * I)) ∧
  (∀ t : ℝ, ∀ x : Hilb (Index v), x ∈ block v t ↔
    ∃ h : x ∈ (B v).domain, B v ⟨x,h⟩ = (t:ℂ) • x) ∧
  HasSum (fun p : Index v => ‖Layers.invFreq freq (wt v) p‖^2) (2 * ∑' p, wt v p) ∧
  ∃ K : Hilb (Index v) →L[ℂ] Hilb (Index v),
    IsCompactOperator K ∧ IsSelfAdjoint K ∧
    (∀ x i, K x i = Layers.invFreq freq (wt v) i * x i) ∧
    (∀ x, ∃ y : (B v).domain, y.val = K x ∧ B v y = x) ∧
    (∀ y : (B v).domain, K (B v y) = y.val)

theorem realize {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ} [Fact (liftL L).PosSemidef]
    (a : Axis m L) : Realization (vec L) := by
  have h := vec_fits a.law
  have ht : Total (vec L) := vec_total
  have hc := vec_cont a.cont
  have hz := vec_lim a.vanish
  have hr := centerXi_tail a.der
  exact ⟨B_selfAdjoint _,actual_rank h ht hc hz hr,eigen_iff _,hs h ht hc hz hr,
    actual_inverse h ht hc hz hr⟩
end Counted

namespace Bound
variable {G : Type} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} {Ω : Type} [CommGroup Ω] [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [IsTopologicalGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  {M : Measure G} {μ : Measure Ω} {pos : G → ℝ} {pn : V → ℕ} {p : V → G}
  [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]

theorem WeilInput.counted {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (w : WeilInput M pos pn p) (A : Coordinates M μ pos pn p)
    (response : ∀ h : ℝ, ∀ hh : 0 < h, h < 1/2 → Response angularT h hh)
    (a : Axis m L) :
    Joint L ∧ Spectral L m ∧
    ∃ f : Fact (liftL L).PosSemidef,
      letI : Fact (liftL L).PosSemidef := f
      FullReadout (vec L) ∧ Counted.Realization (vec L) ∧
      (‖vec L 0‖^2 / 2 ≤ ∑' p, wt (vec L) p →
        ∀ z : ℂ, graphDet (vec L) z = centerXi (I*z) / centerXi 0) := by
  obtain ⟨hj,hs,f,hf⟩ := w.spectral A response a
  let _ : Fact (liftL L).PosSemidef := f
  exact ⟨hj,hs,f,hf,Counted.realize a,a.det₂_of_lower⟩

#print axioms HPGen.Counted.realize
#print axioms HPGen.Bound.WeilInput.closure
#print axioms HPGen.Bound.WeilInput.counted
end Bound
end HPGen
