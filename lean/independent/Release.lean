import Arithmetic
import Probe

/-!
A downstream statement for the manuscript. This file adds no arithmetic
hypothesis. It combines the pre-existing conclusions using uniqueness of
the two-sided inverse of the same partially defined operator.
-/
noncomputable section
open Complex HPGen HPGen.Counted HPGen.Layers
open scoped Classical
namespace HPRelease
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The same compact inverse occurs in the determinant and the pencil. -/
def OneInverse (v : ℝ → E) : Prop :=
  IsSelfAdjoint (B v) ∧
  (∀ t : ℝ, FiniteDimensional ℂ (block v t)) ∧
  (∀ t : ℝ, Module.finrank ℂ (block v t) =
    analyticOrderNatAt riemannZeta (1/2 + t * I)) ∧
  (∀ t : ℝ, ∀ x : Hilb (Index v), x ∈ block v t ↔
    ∃ h : x ∈ (B v).domain, B v ⟨x,h⟩ = (t:ℂ) • x) ∧
  ∃ K : Hilb (Index v) →L[ℂ] Hilb (Index v),
    IsCompactOperator K ∧ IsSelfAdjoint K ∧
    (∀ x i, K x i = entry K i * x i) ∧
    (∀ x, ∃ y : (B v).domain, y.val = K x ∧ B v y = x) ∧
    (∀ y : (B v).domain, K (B v y) = y.val) ∧
    HasSum (fun i => ‖entry K i‖^2) (‖v 0‖^2) ∧
    (∀ z : ℂ, HasProd (fun i => reg (z * entry K i)) (centerXi (I*z) / centerXi 0)) ∧
    ∀ s : ℂ, let z := -I * (s - 1/2)
      diagonalDet K z = centerXi (s - 1/2) / centerXi 0 ∧
      (NontrivialZero s ↔ ¬ IsUnit (1 - z • K)) ∧
      (NontrivialZero s ↔ ∃ y : (B v).domain, y.val ≠ 0 ∧ B v y = z • y.val)

theorem combine {v : ℝ → E} (r : Realization v) (e : ExactInverse v)
    (f : FullSpectrum v) : OneInverse v := by
  obtain ⟨hB,hm,hb,_,_⟩ := r
  obtain ⟨K,hc,ha,hd,hl,hr,hs,hp⟩ := e
  obtain ⟨J,_,_,_,hj,_,hf⟩ := f
  have eq : J = K := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨y,hy,h⟩ := hl x
    exact (congrArg J h.symm).trans ((hj y).trans hy)
  subst J
  exact ⟨hB,HPIndependent.blockFinite v,hm,hb,K,hc,ha,hd,hl,hr,hs,fun z => (hp z).1,hf⟩

/-- A closed arithmetic-source presentation of the counted theorem. -/
theorem integerSource :
    ∃ f : Fact (liftL HPIndependent.sourceL).PosSemidef,
      letI : Fact (liftL HPIndependent.sourceL).PosSemidef := f
      OneInverse (vec HPIndependent.sourceL) := by
  obtain ⟨f,r,e,h⟩ := HPIndependent.sourceModel 
  exact ⟨f,combine r e h⟩

#check HPRelease.integerSource
#print axioms HPRelease.integerSource
end HPRelease

