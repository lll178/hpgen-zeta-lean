import HPGenShift
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.Holder

open MeasureTheory Set Complex FourierTransform SchwartzMap
open scoped ENNReal InnerProductSpace
noncomputable section
namespace HPGen.Moment

/-- The Plancherel transform of the half-line signal extended by zero. -/
def fourierT : Wave half →ₗᵢ[ℂ] Whole :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.comp extendZero

/-- Mathlib normalizes real frequencies in cycles per unit time. -/
def phase (a t : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * a * t) : ℂ) * I)

@[simp] theorem norm_phase (a t : ℝ) : ‖phase a t‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_mem (a : ℝ) : MemLp (phase a) ∞ volume := by
  refine memLp_top_of_bound (show Continuous (phase a) by unfold phase; fun_prop).aestronglyMeasurable
    1 (ae_of_all _ ?_)
  intro t
  exact (norm_phase a t).le

def phaseMul (a : ℝ) : Whole →L[ℂ] Whole :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2 ((phase_mem a).toLp _)

theorem phaseMul_value (a : ℝ) (v : Whole) :
    ∀ᵐ t ∂volume, phaseMul a v t = phase a t * v t := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((phase_mem a).toLp _) v, (phase_mem a).coeFn_toLp] with t ht hv
  change phaseMul a v t = (((phase_mem a).toLp _) t) * v t at ht
  rw [ht,hv]

theorem schwartz_translate (a : ℝ) (f : 𝓢(ℝ,ℂ)) :
    translateFull a (f.toLp 2) = (f.compSubConstCLM ℂ a).toLp 2 := by
  apply Lp.ext
  refine (translate_ae a _).trans ?_
  refine ((measurePreserving_sub_right volume a).quasiMeasurePreserving.ae_eq_comp
    (f.coeFn_toLp 2)).trans ?_
  exact ((f.compSubConstCLM ℂ a).coeFn_toLp 2).symm

theorem schwartz_phase (a : ℝ) (f : 𝓢(ℝ,ℂ)) (t : ℝ) :
    𝓕 (f.compSubConstCLM ℂ a) t = phase a t * 𝓕 f t := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  conv_rhs => rw [← integral_sub_right_eq_self _ a]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [SchwartzMap.compSubConstCLM_apply, smul_eq_mul]
  rw [← mul_assoc, phase, ← Complex.exp_add]
  rw [← add_mul, ← Complex.ofReal_add]
  ring_nf

theorem schwartz_shift (a : ℝ) (f : 𝓢(ℝ,ℂ)) :
    𝓕 (translateFull a (f.toLp 2)) = phaseMul a (𝓕 (f.toLp 2)) := by
  rw [schwartz_translate, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 (f.compSubConstCLM ℂ a)).coeFn_toLp 2,
    phaseMul_value a ((𝓕 f).toLp 2), (𝓕 f).coeFn_toLp 2] with t ht hp hf
  rw [ht,hp,hf,schwartz_phase]

/-- Extend a genuine Schwartz translation identity by continuity in L². -/
theorem fourier_shift_full (a : ℝ) (f : Whole) :
    𝓕 (translateFull a f) = phaseMul a (𝓕 f) := by
  apply DenseRange.induction_on (p := fun g : Whole =>
    𝓕 (translateFull a g) = phaseMul a (𝓕 g))
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (translateFull a).continuous)
      ((phaseMul a).continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
  intro g
  exact schwartz_shift a g

theorem fourier_shift (a : ℝ) (ha : 0 ≤ a) (v : Wave half) :
    ∀ᵐ t ∂volume, fourierT (R a v) t = phase a t * fourierT v t := by
  change ∀ᵐ t ∂volume, 𝓕 (extendZero (R a v)) t = phase a t * 𝓕 (extendZero v) t
  rw [extend_R a ha, fourier_shift_full]
  exact phaseMul_value _ _

/-- The spectral variable in ThetaColumns is angular frequency.
Push forward Plancherel measure rather than changing the signal norm. -/
def angularMeasure : Measure ℝ :=
  (volume : Measure ℝ).map (fun t : ℝ => 2 * Real.pi * t)

theorem angular_preserving :
    MeasurePreserving (fun w : ℝ => w / (2 * Real.pi)) angularMeasure volume := by
  have hm : Measurable (fun w : ℝ => w / (2 * Real.pi)) := by fun_prop
  refine ⟨hm, ?_⟩
  rw [angularMeasure, Measure.map_map hm (by fun_prop)]
  have h : (fun w : ℝ => w / (2 * Real.pi)) ∘ (fun t : ℝ => 2 * Real.pi * t) = id := by
    funext t
    exact mul_div_cancel_left₀ t (by positivity)
  rw [h,Measure.map_id]

def angularT : Wave half →ₗᵢ[ℂ] Wave angularMeasure :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ angular_preserving).comp fourierT

def angularPhase (a w : ℝ) : ℂ := Complex.exp ((↑(-a*w) : ℂ) * I)

theorem angularT_ae (v : Wave half) :
    ∀ᵐ w ∂angularMeasure, angularT v w = fourierT v (w / (2 * Real.pi)) :=
  Lp.coeFn_compMeasurePreserving (fourierT v) angular_preserving

theorem angular_shift (a : ℝ) (ha : 0 ≤ a) (v : Wave half) :
    ∀ᵐ w ∂angularMeasure, angularT (R a v) w = angularPhase a w * angularT v w := by
  filter_upwards [angularT_ae (R a v),angularT_ae v,
    angular_preserving.quasiMeasurePreserving.ae (fourier_shift a ha v)] with w hu hv hf
  rw [hu,hv,hf,phase,angularPhase]
  rw [show -2 * Real.pi * a * (w / (2 * Real.pi)) = -a * w by
    field_simp]

#print axioms fourier_shift
#print axioms angular_shift
end HPGen.Moment

