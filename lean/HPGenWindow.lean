import HPGenCausal
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Real Set ArithmeticFunction
namespace HPGen.Bound

variable {f : ℝ → ℝ} {d : ℝ}

/-- Real form before the support is moved to the causal side. The arithmetic
input is a prime sum only. Its cutoff is exact for a window of width d. -/
structure RealWindow (f : ℝ → ℝ) (d Y C : ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  nz : f ≠ 0
  supp : ∀ x ∉ Icc (-d) d, f x = 0
  upper : ∀ y : ℝ, Y ≤ y →
    (∑ n ∈ Finset.Ioc 0 ⌊Real.exp (y+d)⌋₊ with n.Prime,
        Real.log n * f (Real.log n - y)) ≤
      Real.exp y * mass f + C * Real.exp (y/2)

variable {Y C : ℝ}

def shift (f : ℝ → ℝ) (d : ℝ) (v : ℝ) := f (v+d)

lemma shift_window (hf : RealWindow f d Y C) : Window (shift f d) (2*d) := by
  refine ⟨hf.cont.comp (continuous_id.add continuous_const), fun _ => hf.nonneg _, ?_⟩
  intro x hx
  exact hf.supp _ (fun hz => hx ⟨by linarith [hz.1],by linarith [hz.2]⟩)

lemma shift_ne (hf : RealWindow f d Y C) : shift f d ≠ 0 := by
  intro h
  apply hf.nz
  ext x
  have hx := congrFun h (x-d)
  simpa [shift] using hx

lemma shift_mass : mass (shift f d) = Real.exp (-d) * mass f := by
  unfold mass
  rw [← integral_add_right_eq_self (fun v => Real.exp v * f v) d,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold shift
  rw [← mul_assoc, ← Real.exp_add, show -d + (x+d) = x by ring]

lemma shift_upper (hf : RealWindow f d Y C) :
    PrimeUpper (shift f d) (Y+d) (C * Real.exp (-d/2)) := by
  intro y hy
  have hp := hf.upper (y-d) (by linarith)
  rw [sub_add_cancel] at hp
  unfold primeSum
  rw [shift_mass, ← mul_assoc, ← Real.exp_add, mul_assoc C,
    ← Real.exp_add, show -d/2+y/2=(y-d)/2 by ring, ← sub_eq_add_neg y d]
  refine le_trans ?_ hp
  exact le_of_eq (Finset.sum_congr rfl fun n _ => by
    unfold shift
    rw [show Real.log n - y + d = Real.log n - (y-d) by ring])

lemma smooth_nonneg (hf : Window f d) (a : ℝ) : 0 ≤ smooth f a :=
  mul_nonneg (by positivity) (hf.nonneg _)

lemma smooth_support (hf : Window f d) : Function.support (smooth f) ⊆ Icc 0 (2*d) := by
  intro x hx
  by_contra h
  have hout : -x/2 ∉ Icc (-d) 0 := fun hr => h ⟨by linarith [hr.2], by linarith [hr.1]⟩
  exact hx (by rw [smooth, hf.supp _ hout, mul_zero])

lemma smooth_int (hf : Window f d) : Integrable (smooth f) :=
  (integrableOn_iff_integrable_of_support_subset (smooth_support hf)).mp
    (smooth_cont hf.cont).integrableOn_Icc

lemma smooth_pos (hf : Window f d) (hn : f ≠ 0) : 0 < ∫ a, smooth f a := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have h : smooth f (-2*x) ≠ 0 := by
    unfold smooth
    rw [show -(-2*x)/2 = x by ring]
    exact mul_ne_zero (by positivity) hx
  exact integral_pos_of_integrable_nonneg_ne_zero (smooth_cont hf.cont)
    (smooth_int hf) (smooth_nonneg hf) h

def probability (f : ℝ → ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (smooth f x)

theorem probability_one (hf : Window f d) (h : (∫ x, smooth f x) = 1) :
    IsProbabilityMeasure (probability f) := by
  constructor
  rw [probability, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (smooth_int hf)
      (Filter.Eventually.of_forall (smooth_nonneg hf)), h, ENNReal.ofReal_one]

theorem probability_support (hf : Window f d) :
    ∀ᵐ x ∂probability f, x ∈ Icc 0 (2*d) := by
  apply (ae_withDensity_iff (smooth_cont hf.cont).measurable.ennreal_ofReal).mpr
  filter_upwards with x hx
  apply smooth_support hf
  exact fun h => hx (by simp [h])

theorem probability_read {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : Window f d) (g : ℝ → E) :
    (∫ a, g a ∂probability f) = ∫ a, smooth f a • g a := by
  rw [probability, integral_withDensity_eq_integral_toReal_smul
    (smooth_cont hf.cont).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (smooth_nonneg hf _)]

/-- Exact arithmetic convolution with the constructed probability density.
The zero extension of the counting source accounts for the moving upper endpoint. -/
theorem probability_causal (hf : Window f d) (t : ℝ) :
    (∫ a in Icc 0 t, density f a * source (t-a)) =
      ∫ a, (t-a) * source (t-a) ∂probability f := by
  rw [causal_all hf, probability_read hf]
  simp only [smul_eq_mul]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_
  by_cases h : smooth f a = 0
  · rw [h, zero_mul]
  have ha0 := (smooth_support hf (show a ∈ Function.support (smooth f) from h)).1
  have hta : t < a := lt_of_not_ge (fun hw => ha ⟨ha0,hw⟩)
  have hneg : ¬ 0 ≤ t-a := not_le.mpr (sub_neg.mpr hta)
  simp [source, hneg]


theorem scale_window (hf : Window f d) {r : ℝ} (hr : 0 ≤ r) :
    Window (fun x => r * f x) d :=
  ⟨continuous_const.mul hf.cont, fun x => mul_nonneg hr (hf.nonneg x),
    fun x hx => by rw [hf.supp x hx, mul_zero]⟩

theorem scale_upper (hp : PrimeUpper f Y C) {r : ℝ} (hr : 0 ≤ r) :
    PrimeUpper (fun x => r * f x) Y (r*C) := by
  intro y hy
  have hs : mass (fun x => r * f x) = r * mass f := by
    unfold mass
    simp_rw [mul_left_comm _ r]
    rw [integral_const_mul]
  have hq : primeSum (fun x => r * f x) y = r * primeSum f y := by
    unfold primeSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _
  rw [hq,hs]
  exact (mul_le_mul_of_nonneg_left (hp y hy) hr).trans_eq (by ring)

/-- An arbitrary nonzero arithmetic window may be shifted and normalized.
Nothing is required about uniformity of constants in the window width. -/
theorem prepare (hf : RealWindow f d Y C) :
    ∃ (g : ℝ → ℝ) (Z B : ℝ), Window g (2*d) ∧ PrimeUpper g Z B ∧
      IsProbabilityMeasure (probability g) ∧ (∀ᵐ x ∂probability g, x ∈ Icc 0 (4*d)) ∧
      CausalIdentity g source ∧ UnitVariation (density g) := by
  let r := (∫ a, smooth (shift f d) a)⁻¹
  have hpos := smooth_pos (shift_window hf) (shift_ne hf)
  have hr : 0 ≤ r := (inv_pos.mpr hpos).le
  have hw := scale_window (shift_window hf) hr
  have hp := scale_upper (shift_upper hf) hr
  refine ⟨_,_,_,hw,hp,probability_one hw ?_,?_,causal hw,prime_to_variation hw hp⟩
  · have he : smooth (fun x => r * shift f d x) = fun a => r * smooth (shift f d) a :=
      funext fun _ => mul_left_comm _ _ _
    rw [he, integral_const_mul]
    exact inv_mul_cancel₀ hpos.ne'
  · rw [show 4*d=2*(2*d) by ring]
    exact probability_support hw

#print axioms HPGen.Bound.prepare
#print axioms HPGen.Bound.probability_read
#print axioms HPGen.Bound.probability_causal

end HPGen.Bound
