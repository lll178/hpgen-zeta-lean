import HPGenFourier
import HPGenAttenuation
import HPGenExchange

noncomputable section
open MeasureTheory Set Complex FourierTransform SchwartzMap Filter
open scoped InnerProductSpace ContDiff
namespace HPGen.Moment

theorem fourier_ae_integral (f : Whole) (hf : Integrable (f : ℝ → ℂ)) :
    ∀ᵐ t ∂volume, (𝓕 f) t = 𝓕 (f : ℝ → ℂ) t := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕 f)).locallyIntegrable fact_one_le_two_ennreal.elim
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf).locallyIntegrable
  intro g hg hs
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hg₁.toSchwartzMap hg₂
  have he : (∫ t, 𝓕 φ t • f t) = ∫ t, φ t • 𝓕 (f : ℝ → ℂ) t := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner φ.integrable hf
  calc
    _ = Lp.toTemperedDistributionCLM ℂ volume 2 (𝓕 f) φ := by simp [φ]
    _ = ∫ t, 𝓕 φ t • f t := by
      rw [Lp.toTemperedDistributionCLM_apply, ← Lp.fourier_toTemperedDistribution_eq,
        TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    _ = _ := by simpa [φ] using he

theorem angular_integral (v : Wave half) (hv : Integrable (v : ℝ → ℂ) half) :
    ∀ᵐ w ∂angularMeasure, angularT v w =
      ∫ t : ℝ, v t * Complex.exp (-(↑w * I) * ↑t) ∂half := by
  have he : Integrable (extendZero v : ℝ → ℂ) :=
    (integrable_indicator_iff measurableSet_Ici |>.mpr hv).congr (extendZero_ae v).symm
  filter_upwards [angularT_ae v, angular_preserving.quasiMeasurePreserving.ae
    (fourier_ae_integral (extendZero v) he)] with w hw ht
  change 𝓕 (extendZero v) (w / (2 * Real.pi)) = _ at ht
  unfold half
  rw [hw, show fourierT v = 𝓕 (extendZero v) from rfl, ht,
    Real.fourier_real_eq_integral_exp_smul, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [extendZero_ae v] with t ht
  rw [ht]
  by_cases h : t ∈ Ici (0:ℝ)
  · simp only [indicator_of_mem h, smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  · simp [h]

#print axioms angular_integral
end HPGen.Moment

