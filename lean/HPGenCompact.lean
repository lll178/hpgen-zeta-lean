import HPGenFibre
import Mathlib.MeasureTheory.Group.Integral

/-! The external input in logarithm × compact-kernel coordinates.
The compact coordinate of the translating class is parametrized by its
inverse, ranging over the whole compact group. No fibre formula is assumed. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
namespace HPGen.Bound

variable {Ω : Type} [Group Ω] [TopologicalSpace Ω] [IsTopologicalGroup Ω]
  [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]

def coordinatePrime (c : ℕ → Ω) (f : ℝ → Ω → ℝ) (y : ℝ) (z : Ω) (n : ℕ) :=
  if n.Prime then Real.log n * f (Real.log n-y) (c n * z) else 0

/-- External single-character estimate in product coordinates.
The prime phases need not be trivial, independent, or equidistributed. -/
def ProductBound (μ : Measure Ω) (c : ℕ → Ω) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ f : ℝ → Ω → ℝ, Continuous f.uncurry ∧
    (∀ v z, 0 ≤ f v z) ∧ (∃ v z, f v z ≠ 0) ∧
    (∀ v z, f v z ≠ 0 → |v| < d) ∧
    ∃ C Y : ℝ, ∀ y : ℝ, Y ≤ y → ∀ z : Ω, (∑' n : ℕ, coordinatePrime c f y z n) ≤
      Real.exp y * (∫ v : ℝ, ∫ b : Ω, Real.exp v * f v b ∂μ) + C * Real.exp (y/2)

omit [TopologicalSpace Ω] [IsTopologicalGroup Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem finite_primes (c : ℕ → Ω) (f : ℝ → Ω → ℝ) {d : ℝ}
    (hs : ∀ v z, f v z ≠ 0 → |v| < d) (y : ℝ) (z : Ω) :
    (∑' n : ℕ, coordinatePrime c f y z n) =
      ∑ n ∈ primes (y+d), Real.log n * f (Real.log n-y) (c n * z) := by
  rw [tsum_eq_sum (s := primes (y+d))]
  · exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_filter.mp hn).2
  intro n hn
  unfold coordinatePrime
  split
  next hp =>
    apply mul_eq_zero_of_right
    by_contra he
    have hl := (abs_lt.mp (hs _ _ he)).2
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hp.pos
    have hn' : (n : ℝ) ≤ Real.exp (y+d) :=
      (Real.log_le_iff_le_exp hn0).mp (by linarith)
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos,Nat.le_floor hn'⟩,hp⟩)
  rfl

theorem ProductBound.to_capacity {c : ℕ → Ω} (h : ProductBound μ c) : Capacity μ := by
  intro d hd
  obtain ⟨f,hf,hn,⟨a,b,hb⟩,hs,C,Y,hu⟩ := h d hd
  let u (v : ℝ) := ∫ z, f v z ∂μ
  have hcont (x : ℝ) : Continuous (f x) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have hu0 : Continuous u := by
    simpa [u] using continuous_parametric_integral_of_continuous
      (μ := μ) (f := f) hf (isCompact_univ (X := Ω))
  have hpos : 0 < u a := (hcont a).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (hn a) hb
  refine ⟨⟨u, (fun n y z => f (Real.log n-y) (c n * z)), hu0,
    (fun v => integral_nonneg (hn v)), (fun hz => hpos.ne' (congrFun hz a)), ?_, ?_, ?_, C,Y,?_⟩⟩
  · intro v hv
    have he : f v = 0 := by
      funext z
      by_contra hne
      exact hv (abs_le.mp (hs _ _ hne).le)
    simp [u,he]
  · intro n y
    exact ((hcont _).comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro n y
    exact integral_mul_left_eq_self _ _
  · intro y hy z
    have hh := hu y hy z
    rw [finite_primes c f hs] at hh
    simpa only [mass, u, integral_const_mul] using hh

#print axioms ProductBound.to_capacity
end HPGen.Bound
