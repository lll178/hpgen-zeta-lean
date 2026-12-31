import HPGenShift
import HPGenTaylor
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! L² has no point evaluations. Pair against indicators of finite-measure
sets, interchange genuine integrable functions, then recover an a.e. statement. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal
namespace HPGen.Moment
open HPGen.Bound

theorem pointwise_read {ν : Measure ℝ} [SigmaFinite ν] {U : ℝ → Wave half}
    {K : ℝ → ℝ → ℂ}
    (hU : Integrable U ν) (hK : Integrable K.uncurry (ν.prod half))
    (h : ∀ a, (U a : ℝ → ℂ) =ᵐ[half] K a) :
    ((∫ a, U a ∂ν) : Wave half) =ᵐ[half] (fun t => ∫ a, K a t ∂ν) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ hs
    exact integrableOn_Lp_of_measure_ne_top _ fact_one_le_two_ennreal.elim hs.ne
  · exact fun _ _ _ => hK.integral_prod_right.integrableOn
  intro s hs hfin
  let p := indicatorConstLp 2 hs hfin.ne (1 : ℂ)
  have eq (v : Wave half) : ⟪p,v⟫_ℂ = ∫ t in s, v t ∂half := by
    simpa [RCLike.inner_apply] using
      L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hs hfin.ne (1 : ℂ) v
  have hprod : Integrable K.uncurry (ν.prod (half.restrict s)) :=
    hK.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [← eq, ← integral_inner hU, ← integral_integral_swap hprod]
  apply integral_congr_ae
  filter_upwards with a
  rw [eq]
  exact integral_congr_ae (ae_restrict_of_ae (h a))

def src (k : ℕ) (t : ℝ) := (source t : ℂ) * (t : ℂ)^k

theorem src_meas (k : ℕ) : Measurable (src k) :=
  (Complex.measurable_ofReal.comp source_measurable).mul (Complex.measurable_ofReal.pow_const _)

theorem src_int (k : ℕ) : Integrable (src k) := by
  have hs : Function.support (src k) ⊆ Ici (0:ℝ) := by
    intro x hx
    change 0 ≤ x
    exact le_of_not_gt fun h => hx (by simp [src,source,not_le.mpr h])
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  have he : IntegrableOn (fun t : ℝ => Real.exp ((-1/16)*t)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (by norm_num) _)
  refine (he.const_mul (expConst k)).mono' (src_meas k).aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_
  rw [src,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (source_nonneg _),abs_of_nonneg ht,mul_comm,
    show -1/16*t = -(t/16) by ring]
  exact source_moment_tail _ ht

theorem shifted_prod {ν : Measure ℝ} [SigmaFinite ν] (g : ℝ → ℂ) (k : ℕ)
    (hg : Continuous g) (hi : Integrable g ν) :
    Integrable (Function.uncurry (fun a t => g a * src k (t-a))) (ν.prod half) := by
  have hm : Measurable (Function.uncurry (fun a t => g a * src k (t-a))) :=
    (hg.measurable.comp measurable_fst).mul
      ((src_meas k).comp (measurable_snd.sub measurable_fst))
  apply Integrable.mono_measure (ν := ν.prod volume) _ (Measure.prod_mono le_rfl Measure.restrict_le_self)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨.of_forall fun a => ((src_int k).comp_sub_right a).const_mul (g a), ?_⟩
  simp only [Function.uncurry_apply_pair, norm_mul, integral_const_mul]
  have he (a : ℝ) : (∫ t, ‖src k (t-a)‖) = ∫ t, ‖src k t‖ :=
    integral_sub_right_eq_self (μ := volume) (fun t => ‖src k t‖) a
  simp_rw [he]
  exact hi.norm.mul_const _

theorem read_translate {ν : Measure ℝ} [SigmaFinite ν]
    (hν : ∀ᵐ a ∂ν, 0 ≤ a) (g : ℝ → ℂ) (k : ℕ) (hg : Continuous g) (hi : Integrable g ν) :
    ∀ᵐ t ∂half, (∫ a, g a • R a (sourceMoment k) ∂ν) t =
      ∫ a, g a * ((source (t-a) : ℂ) * ((t-a:ℝ):ℂ)^k) ∂ν := by
  apply pointwise_read (K := fun a t => g a * src k (t-a)) _ (shifted_prod g k hg hi)
  · intro a
    filter_upwards [Lp.coeFn_smul (g a) (R a (sourceMoment k)), R_source_ae a k] with t h1 h2
    rw [h1, Pi.smul_apply, h2]; rfl
  · apply (hi.norm.mul_const ‖sourceMoment k‖).mono'
      (hg.smul (R_continuous _)).aestronglyMeasurable
    filter_upwards [hν] with a ha
    change ‖g a • R a (sourceMoment k)‖ ≤ ‖g a‖ * ‖sourceMoment k‖
    rw [norm_smul,R_norm a ha]

theorem read_prob {d : ℝ} {f : ℝ → ℝ} (hf : Window f d)
    (g : ℝ → ℂ) (k : ℕ) (hg : Continuous g) :
    ∀ᵐ t ∂half, (∫ a, g a • R a (sourceMoment k) ∂probability f) t =
      ∫ a, g a * ((source (t-a) : ℂ) * ((t-a:ℝ):ℂ)^k) ∂probability f := by
  have : IsFiniteMeasure (probability f) := by
    constructor
    rw [probability, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (smooth_int hf)
        (Filter.Eventually.of_forall (smooth_nonneg hf))]
    exact ENNReal.ofReal_lt_top
  apply read_translate ((probability_support hf).mono fun _ hx => hx.1) g k hg
  rw [probability,integrable_withDensity_iff_integrable_smul' (smooth_cont hf.cont).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (smooth_nonneg hf _)]
  have hs : Function.support (fun a => smooth f a • g a) ⊆ Icc 0 (2*d) := by
    intro a ha
    apply smooth_support hf
    exact fun he => ha (show smooth f a • g a = 0 by rw [he,zero_smul])
  exact (integrableOn_iff_integrable_of_support_subset hs).mp
    ((smooth_cont hf.cont).smul hg).integrableOn_Icc

theorem read_half (g : ℝ → ℂ) (k : ℕ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∀ᵐ t ∂half, (∫ a, g a • R a (sourceMoment k) ∂half) t =
      ∫ a, g a * ((source (t-a) : ℂ) * ((t-a:ℝ):ℂ)^k) ∂half :=
  read_translate (ae_restrict_mem measurableSet_Ici) g k hg
    (hg.integrable_of_hasCompactSupport hc).integrableOn

#print axioms read_translate
end HPGen.Moment
