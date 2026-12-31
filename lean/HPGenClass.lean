import HPGenClosure
import Mathlib.MeasureTheory.Integral.Prod

/-! One external estimate, with its original order of quantifiers. We use
only the trivial-character consequence. Place and Haar identifications
are recorded separately so none of them is inferred from the estimate. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
namespace HPGen.Bound

variable {G : Type} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G]
  {V : Type} {Ω : Type} [CommGroup Ω] [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [IsTopologicalGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [SecondCountableTopology Ω]

/-- The trivial character specialization in class-group variables.
The compact support and nonvanishing conditions refer to the *same* test. -/
def ClassEstimate (M : Measure G) (pos : G → ℝ) (pn : V → ℕ) (p : V → G) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧
  0 ≤ f ∧ f ≠ 0 ∧ (∀ u, f u ≠ 0 → |pos u| < d) ∧
  ∃ C Y : ℝ, ∀ z, Y ≤ pos z →
    (∑' v, Real.log (pn v) * f (p v * z⁻¹)) ≤
      Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u ∂M) + C * Real.exp (pos z/2)

/-- Geometric and normalization data, independent of any prime bound. -/
structure Coordinates (M : Measure G) (μ : Measure Ω) (pos : G → ℝ)
    (pn : V → ℕ) (p : V → G) where
  e : (ℝ × Ω) ≃ₜ G
  preserve : MeasurePreserving e (volume.prod μ) M
  read : ∀ y b, pos (e (y,b)) = y
  char : ∀ x y a b, e (x,a) * (e (y,b))⁻¹ = e (x-y,a*b⁻¹)
  places : V ≃ {n : ℕ // n.Prime}
  norm : ∀ v, pn v = (places v).val
  phase : ℕ → Ω
  identify : ∀ v, p v = e (Real.log (pn v), phase (pn v))

variable {M : Measure G} {μ : Measure Ω} {pos : G → ℝ} {pn : V → ℕ} {p : V → G}
  [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]

omit [IsOpenPosMeasure μ] [IsMulLeftInvariant μ] [IsTopologicalGroup G] [IsTopologicalGroup Ω] in
theorem Coordinates.pull (A : Coordinates M μ pos pn p)
    (b : ClassEstimate M pos pn p) : ProductBound μ A.phase := by
  intro d hd
  obtain ⟨f,hf,_,hn,hz,hs,C,Y,hh⟩ := b d hd
  let F : ℝ → Ω → ℝ := fun x a => f (A.e (x,a))
  have hF : Continuous F.uncurry := hf.comp A.e.continuous
  have hsup (x : ℝ) (a : Ω) (hne : F x a ≠ 0) : |x| < d := by
    simpa only [A.read] using hs (A.e (x,a)) hne
  refine ⟨F,hF,fun _ _ => hn _,?_,hsup,C,Y,?_⟩
  · by_contra! he
    apply hz
    funext g
    obtain ⟨⟨x,a⟩,rfl⟩ := A.e.surjective g
    exact he x a
  intro y hy z
  have hpr : (∑' n : ℕ, coordinatePrime A.phase F y z n) =
      ∑' v, Real.log (pn v) * f (p v * (A.e (y,z⁻¹))⁻¹) := by
    have hsub : Function.support (coordinatePrime A.phase F y z) ⊆ {n | Nat.Prime n} := by
      intro n h
      by_contra he
      exact h (show coordinatePrime A.phase F y z n = 0 by simp [coordinatePrime,
        show ¬ Nat.Prime n from he])
    rw [← tsum_subtype_eq_of_support_subset hsub]
    change (∑' n : {m : ℕ // m.Prime}, coordinatePrime A.phase F y z n.val) = _
    rw [← A.places.tsum_eq (fun n => coordinatePrime A.phase F y z n.val)]
    apply tsum_congr
    intro v
    simp only [A.identify v, A.char, inv_inv, A.norm, coordinatePrime, ite_eq_left (A.places v).property]
    rfl
  let g : ℝ × Ω → ℝ := fun u => Real.exp u.1 * f (A.e u)
  have hcomp : Continuous g := (Real.continuous_exp.comp continuous_fst).mul hF
  have hsub : Function.support g ⊆ Icc (-d) d ×ˢ (univ : Set Ω) := by
    rintro ⟨x,a⟩ hx
    refine ⟨abs_le.mp (hsup x a ?_).le,mem_univ _⟩
    exact fun e => hx (mul_eq_zero_of_right _ e)
  have hi : Integrable g (volume.prod μ) :=
    (integrableOn_iff_integrable_of_support_subset hsub).mp
      (hcomp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ))
  have hmass := A.preserve.integral_comp A.e.measurableEmbedding
    (fun u => Real.exp (pos u) * f u)
  have hpos (w : ℝ × Ω) : pos (A.e w) = w.1 := A.read w.1 w.2
  simp only [hpos] at hmass
  have hu := hh (A.e (y,z⁻¹)) (by rwa [A.read])
  rw [A.read,← hmass,show (fun w : ℝ × Ω => Real.exp w.1 * f (A.e w)) = g from rfl,
    integral_prod g hi] at hu
  rw [hpr]
  exact hu

omit [IsTopologicalGroup G] in
theorem Coordinates.closure (A : Coordinates M μ pos pn p) (b : ClassEstimate M pos pn p) :
    Dense (Submodule.span ℂ (Set.range Moment.delays) : Set (Moment.Wave Moment.half)) :=
  Moment.time_closure (A.pull b)

#print axioms Coordinates.closure
end HPGen.Bound
