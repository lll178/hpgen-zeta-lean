import HPGenMoment
import HPGenBound

/-! Specialize the moment argument to the actual arithmetic source. -/
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology ENNReal
noncomputable section
namespace HPGen.Moment
open HPGen.Bound

abbrev half : Measure ℝ := volume.restrict (Ici 0)

private lemma exp_half {c : ℝ} (hc : c < 0) :
    Integrable (fun t : ℝ => Real.exp (c*t)) half :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi hc 0)

/-- The arithmetic source has all time powers in L² on the half-axis. -/
theorem source_mem_pow (n : ℕ) :
    MemLp (fun t => (source t : ℂ) * (t : ℂ)^n) 2 half := by
  have hm : Measurable (fun t => (source t : ℂ) * (t : ℂ)^n) :=
    (Complex.measurable_ofReal.comp source_measurable).mul
      (Complex.measurable_ofReal.pow_const _)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hex : (-1/4:ℝ) ∈ interior (integrableExpSet id half) := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [gt_mem_nhds (show (-1/4:ℝ) < 0 by norm_num)] with c hc
    exact exp_half hc
  have ht := (integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet hex
    (n*2)).const_mul 4
  refine ht.mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht' => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, norm_pow, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (source_nonneg _)]
  have hsq := pow_le_pow_left₀ (source_nonneg t) (source_exp_tail ht') 2
  have hexp : (Real.exp ((-1/8)*t))^2 = Real.exp ((-1/4)*t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [mul_pow, pow_mul]
  exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq
    (by simp only [mul_pow, hexp, id_eq]; ring)

/-- Use the exponential majorant only near zero, on the original L² space. -/
theorem source_exp_moment :
    ∀ᶠ a : ℝ in 𝓝 0, MemLp (fun t => (source t : ℂ) * (Real.exp (a*t) : ℂ)) 2 half := by
  filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)] with a ha
  have hm : Measurable (fun t => (source t : ℂ) * (Real.exp (a*t) : ℂ)) :=
    (Complex.measurable_ofReal.comp source_measurable).mul
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id)))
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have ht := (exp_half (show (-1/8 + a)*2 < 0 by linarith)).const_mul 4
  refine ht.mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht' => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (source_nonneg _),
    abs_of_pos (Real.exp_pos _)]
  refine (pow_le_pow_left₀ (mul_nonneg (source_nonneg _) (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right (source_exp_tail ht') (Real.exp_pos _).le) 2).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, mul_pow, sq (Real.exp _), ← Real.exp_add]
  rw [show -1/8*t + a*t + (-1/8*t + a*t) = (-1/8+a)*2*t by ring]
  norm_num

def sourceMoment (n : ℕ) : Wave half :=
  (source_mem_pow n).toLp (fun t => (source t : ℂ) * (t : ℂ)^n)

theorem source_delay_total {R : ℝ → Wave half →L[ℂ] Wave half}
    (hR : ∀ a ≥ 0, ∀ b ≥ 0, ∀ v, R a (R b v) = R (a+b) v)
    (hc : ∀ v, ContinuousOn (fun a => R a v) (Ici 0))
    (h0 : ∀ v, R 0 v = v)
    (hb : ∀ n, ∀ δ : ℝ, 0 < δ → CutoffBounds (fun a => R a) sourceMoment n δ) :
    Dense (Submodule.span ℂ (Set.range fun a : Ici (0:ℝ) => R a (sourceMoment 0)) :
      Set (Wave half)) :=
  delay_total hR hc h0 hb (fun n => (source_mem_pow n).coeFn_toLp)
    (ae_restrict_of_forall_mem measurableSet_Ici fun _ ht => (source_bounds ht).1.ne')
    source_exp_moment

end HPGen.Moment
#print axioms HPGen.Moment.source_delay_total

