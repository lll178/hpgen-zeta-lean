import HPGenIntegral
import HPGenLaplace

noncomputable section
open MeasureTheory Set Complex Filter ProbabilityTheory Topology
open scoped InnerProductSpace
namespace HPGen.Moment
open HPGen.Bound HPGen.Laplace

def tilted (a t : ℝ) : ℂ := ↑(source t * Real.exp (a*t))

private lemma tilt_est {a t : ℝ} (ht : 0 ≤ t) :
    ‖tilted a t‖ ≤ (1 + t) * Real.exp ((a-1/4)*t) := by
  rw [tilted, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (source_nonneg _) (Real.exp_pos _).le)]
  apply (mul_le_mul_of_nonneg_right (source_bounds ht).2 (Real.exp_pos (a*t)).le).trans
  rw [show (1/2 : ℝ) * Real.exp (-t/4) * (1+t/2) * Real.exp (a*t) =
    (1/2 + t/4) * (Real.exp (-t/4) * Real.exp (a*t)) by ring,
    ← Real.exp_add, show -t/4+a*t=(a-1/4)*t by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

lemma tilt_mem {a : ℝ} (ha : a < 1/4) : MemLp (tilted a) 2 half := by
  have hm : Measurable (tilted a) := Complex.measurable_ofReal.comp (source_measurable.mul
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hi := integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet
    (negative_interior (show 2*(a - 1/4) < 0 by linarith))
  refine (((hi 0).add ((hi 1).const_mul 2)).add (hi 2)).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable ?_
  apply ae_restrict_of_forall_mem measurableSet_Ici
  intro t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (tilt_est (a := a) ht) 2).trans_eq
  simp only [Pi.add_apply,id_eq, abs_of_nonneg (show 0 ≤ t from ht), mul_pow,
    sq (Real.exp _), ← Real.exp_add,
    show (a-1/4)*t+(a-1/4)*t=2*(a-1/4)*t by ring]
  ring

def tilt {a : ℝ} (ha : a < 1/4) : Wave half :=
  (tilt_mem ha).toLp _

lemma tilt_ae {a : ℝ} (ha : a < 1/4) : (tilt ha : ℝ → ℂ) =ᵐ[half] tilted a :=
  (tilt_mem ha).coeFn_toLp

lemma tilt_zero : tilt (show (0:ℝ) < 1/4 by norm_num) = sourceMoment 0 := by
  apply Lp.ext
  filter_upwards [tilt_ae (show (0:ℝ) < 1/4 by norm_num),(source_mem_pow 0).coeFn_toLp]
    with t ht hs
  change sourceMoment 0 t = _ at hs
  simp [ht,hs,tilted]

lemma tilt_neg {h : ℝ} (hh : 0 < h) :
    attenuation hh (sourceMoment 0) = tilt (show -h/2 < 1/4 by linarith) := by
  apply Lp.ext
  filter_upwards [tilt_ae (show -h/2 < 1/4 by linarith),
    attenuation_value hh (sourceMoment 0),(source_mem_pow 0).coeFn_toLp] with t ht hu hs
  change sourceMoment 0 t = _ at hs
  simp [ht,hu,hs,tilted,mul_comm]

lemma tilt_fourier {a : ℝ} (ha : a < 1/4) :
    ∀ᵐ w ∂angularMeasure, angularT (tilt ha) w = Q (↑w * I - ↑a) := by
  have hi : Integrable (tilted a) half := (exp_integrable ha).ofReal
  filter_upwards [angular_integral (tilt ha) (hi.congr (tilt_ae ha).symm)] with w hw
  rw [hw,Q]
  apply integral_congr_ae
  filter_upwards [tilt_ae ha] with t ht
  rw [ht,tilted,ofReal_mul,ofReal_exp,ofReal_mul,mul_assoc,← Complex.exp_add]
  ring_nf

lemma tilt_real {a x : ℝ} (ha : a < 1/4) (hx : 0 < x) :
    ⟪tilt ha,probe x⟫_ℂ = Q (↑x / 2 - ↑a) := by
  rw [L2.inner_def,Q]
  apply integral_congr_ae
  filter_upwards [tilt_ae ha,probe_value hx] with t ht hu
  rw [RCLike.inner_apply,ht,hu,tilted,conj_ofReal,ofReal_mul,mul_left_comm,ofReal_exp,
    ofReal_exp,← Complex.exp_add]
  push_cast
  ring_nf

#print axioms tilt_fourier
#print axioms tilt_real
end HPGen.Moment

