import HPGenGammaReal
import HPGenLaplace

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology
namespace HPGen.Laplace
open HPGen.Bound HPGen.Moment

theorem q_integrable {s : ℂ} (hs : -1/4 < s.re) :
    Integrable (fun t : ℝ => (source t : ℂ) * Complex.exp (-s * t)) half := by
  have hmeas : Measurable (fun t : ℝ => (source t : ℂ) * Complex.exp (-s * t)) :=
    (Complex.measurable_ofReal.comp source_measurable).mul
      (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.measurable_ofReal))
  refine (exp_integrable (show -s.re < 1/4 by linarith)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with t
  simp [Complex.norm_exp,Complex.mul_re,abs_of_nonneg (source_nonneg t)]

theorem q_real {a : ℝ} :
    Q (a : ℂ) = ↑(∫ t : ℝ, source t * Real.exp (-a*t) ∂half) := by
  rw [Q,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg]

theorem q_real_pos {a : ℝ} (ha : -1/4 < a) : 0 < (Q (a:ℂ)).re := by
  rw [q_real,Complex.ofReal_re]
  refine (integral_pos_iff_support_of_nonneg (fun t =>
    mul_nonneg (source_nonneg t) (Real.exp_pos _).le)
    (exp_integrable (show -a < 1/4 by linarith))).mpr ?_
  have hμ : 0 < half (Ici 0) := by
    rw [half,Measure.restrict_apply measurableSet_Ici,inter_self,Real.volume_Ici]
    exact ENNReal.zero_lt_top
  exact hμ.trans_le (measure_mono fun t ht =>
    (mul_pos (source_bounds ht).1 (Real.exp_pos _)).ne')

theorem q_real_ne {a : ℝ} (ha : -1/4 < a) : Q (a:ℂ) ≠ 0 := by
  intro he
  have h := q_real_pos ha
  rw [he,Complex.zero_re] at h
  exact lt_irrefl _ h

lemma center_nonzero_right {x : ℝ} (hx : 0 ≤ x) : centerXi x ≠ 0 := by
  have h1 : -1/2 < (x:ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hp : 0 < (1/2 + (x:ℂ)).re := by
    rw [Complex.add_re,Complex.div_ofNat_re,Complex.one_re]; linarith
  have hn : (1/2 + (x:ℂ)) ≠ 0 := by
    intro he
    rw [he,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  have hq := q_real_ne (show -1/4 < x/2 by linarith)
  push_cast at hq
  rw [center_eq h1]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ hn)
    (Complex.Gammaℝ_ne_zero_of_re_pos hp)) (by norm_num)) hq

theorem center_nonzero (x : ℝ) : centerXi x ≠ 0 := by
  rcases le_total 0 x with h|h
  · exact center_nonzero_right h
  · rw [← centerXi_even, ← Complex.ofReal_neg]
    exact center_nonzero_right (neg_nonneg.mpr h)

theorem center_pos (x : ℝ) : 0 < centerXiReal x := by
  have hc : Continuous centerXiReal :=
    Complex.continuous_re.comp (centerXi_analytic.continuous.comp Complex.continuous_ofReal)
  have ha : centerXiReal (1/2) = 1/4 := by
    unfold centerXiReal
    push_cast
    rw [centerXi_anchor,Complex.div_ofNat_re,Complex.one_re]
  by_contra! h
  have hzero : (0:ℝ) ∈ uIcc (centerXiReal x) (centerXiReal (1/2)) := by
    rw [ha,uIcc_of_le (by linarith)]
    exact ⟨h,by norm_num⟩
  obtain ⟨u,_,hu⟩ := intermediate_value_uIcc hc.continuousOn hzero
  exact center_nonzero u (by rw [← centerXiReal_cast, hu,Complex.ofReal_zero])


theorem center_real_formula {x : ℝ} (hx : 0 ≤ x) :
    centerXiReal x = (GammaKernel.W x).re * (Q ((x/2 : ℝ) : ℂ)).re := by
  have h : -1/2 < (x:ℂ).re := by rw [Complex.ofReal_re]; linarith
  rw [centerXiReal,center_eq h]
  change (GammaKernel.W x * Q ((x:ℂ)/2)).re = _
  have h2 : (x:ℂ)/2 = ((x/2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h2,q_real, ← GammaKernel.W_real x,Complex.mul_re]
  simp

theorem q_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (Q (b:ℂ)).re ≤ (Q (a:ℂ)).re := by
  rw [q_real,q_real,Complex.ofReal_re,Complex.ofReal_re]
  refine integral_mono_ae (exp_integrable (by linarith : -b < 1/4))
    (exp_integrable (by linarith : -a < 1/4)) ?_
  apply ae_restrict_of_forall_mem measurableSet_Ici
  intro t ht
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) ht))
    (source_nonneg t)

/-- A real two-step growth bound combining Gamma recurrence and positivity
of the original causal source. No estimate for a logarithmic derivative is used. -/
theorem center_step_le {x : ℝ} (hx : 0 ≤ x) :
    centerXiReal (x+2) ≤ 125*(x+1) * centerXiReal x := by
  have hp : 0 ≤ x + 2 := by linarith
  rw [center_real_formula hp,center_real_formula hx,← mul_assoc]
  have hw := (div_le_iff₀ (GammaKernel.W_pos hx)).mp (GammaKernel.W_step_le hx)
  have hq := q_antitone (show 0 ≤ x/2 by linarith)
    (show x/2 ≤ (x+2)/2 by linarith)
  exact (mul_le_mul_of_nonneg_left hq (GammaKernel.W_pos hp).le).trans
    (mul_le_mul_of_nonneg_right hw (q_real_pos (show -1/4 < x/2 by linarith)).le)

#print axioms HPGen.Laplace.center_step_le

#print axioms HPGen.Laplace.center_pos
#print axioms HPGen.Laplace.q_integrable

end HPGen.Laplace
