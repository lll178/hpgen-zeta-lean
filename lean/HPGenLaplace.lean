import HPGenSource
import HPGenCausal
import HPGenXi
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Set Filter Complex ProbabilityTheory
open scoped Topology
namespace HPGen.Laplace
open HPGen.Bound HPGen.Moment


/-- The genuine time-source Laplace transform. -/
def Q (s : ℂ) : ℂ :=
  ∫ t : ℝ, (source t : ℂ) * Complex.exp (-s * t) ∂half

/-- A single causal atom before translation by 2 log n. -/
def atom (w : ℂ) : ℝ → ℂ :=
  (Ici 0).indicator (fun t : ℝ =>
    (1/2:ℂ) * (Complex.exp (-w/2 * t) - 1/2 * ((t : ℂ) * Complex.exp (-w/2*t))))

lemma negative_interior {a : ℝ} (ha : a < 0) :
    a ∈ interior (integrableExpSet id half) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [gt_mem_nhds ha] with b hb
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi hb 0)

lemma left_formula {z : ℂ} (hz : z.re < 0) : complexMGF id half z = -(z⁻¹) := by
  simp only [complexMGF, id_eq, half, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi hz]
  simp [div_eq_mul_inv]

lemma left_moment {z : ℂ} (hz : z.re < 0) :
    (∫ x : ℝ, (x:ℂ) * Complex.exp (z * x) ∂half) = (z^2)⁻¹ := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have h := hasDerivAt_complexMGF (z:=z) (negative_interior hz)
  have h' : HasDerivAt (complexMGF id half) ((z^2)⁻¹) z := by
    have hd := (hasDerivAt_inv hn).neg
    rw [neg_neg] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds hz)] with w hw
    exact left_formula hw
  exact h.unique h'

lemma weighted_int {z : ℂ} (hz : z.re < 0) :
    Integrable (fun x : ℝ => (x:ℂ) * Complex.exp (z * x)) half := by
  simpa only [pow_one,id_eq] using
    integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet
      (z:=z) (negative_interior hz) 1

lemma exponential_int {z : ℂ} (hz : z.re < 0) :
    Integrable (fun x : ℝ => Complex.exp (z * x)) half :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_complex_Ioi hz 0)

lemma neg_half {w : ℂ} (hw : 0 < w.re) : (-w/2).re < 0 := by
  simp [Complex.div_ofNat_re]
  linarith

lemma atom_int {w : ℂ} (hw : 0 < w.re) : Integrable (atom w) := by
  rw [atom, integrable_indicator_iff measurableSet_Ici]
  exact ((exponential_int (neg_half hw)).sub
    ((weighted_int (neg_half hw)).const_mul (1/2:ℂ))).const_mul (1/2:ℂ)

lemma atom_value {w : ℂ} (hw : 0 < w.re) :
    (∫ t, atom w t) = (w-1)/w^2 := by
  have h := neg_half hw
  have hn : w ≠ 0 := by rintro rfl; simp at hw
  have h0 : (∫ x : ℝ, Complex.exp (-w/2 * x) ∂half) = -(-w/2)⁻¹ := left_formula h
  rw [atom, integral_indicator measurableSet_Ici]
  change (∫ t : ℝ, (1/2:ℂ) * (Complex.exp (-w/2 * t) - 1/2 *
    ((t : ℂ) * Complex.exp (-w/2*t))) ∂half) = _
  rw [integral_const_mul, integral_sub (exponential_int h) ((weighted_int h).const_mul _),
    integral_const_mul, h0, left_moment h]
  field_simp

def term (w : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  1 / (n:ℂ)^w * atom w (t - delay n)

lemma term_zero {w : ℂ} (hw : 1 < w.re) {t : ℝ} {n : ℕ} (hn : n ∉ terms t) :
    term w n t = 0 := by
  rcases eq_or_ne n 0 with h|h
  · rw [term,h,Nat.cast_zero, Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hw),
      div_zero,zero_mul]
  · have ht : t < delay n := lt_of_not_ge fun he => hn (mem_terms.mpr ⟨Nat.pos_of_ne_zero h,he⟩)
    rw [term, atom, indicator_of_notMem (show t-delay n ∉ Ici (0:ℝ) from
      not_le.mpr (sub_neg.mpr ht)), mul_zero]

lemma term_value {s w : ℂ} (hw : w = 1/2+2*s) {t : ℝ} {n : ℕ} (hn : n ∈ terms t) :
    term w n t = (↑((1/2:ℝ) * Real.exp (-t/4)) : ℂ)
      * (↑(1 - t/2 + Real.log n) : ℂ) * Complex.exp (-s*t) := by
  obtain ⟨hn0,hnt⟩ := mem_terms.mp hn
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hlog : Complex.log n = (Real.log n:ℂ) := by
    rw [Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast]
  rw [term, atom, indicator_of_mem (show t-delay n ∈ Ici (0:ℝ) from sub_nonneg.mpr hnt),
    one_div,Complex.cpow_def_of_ne_zero hn',← Complex.exp_neg,hlog]
  have he : Complex.exp (-((Real.log n:ℂ) * w)) * Complex.exp (-w/2 * (t-delay n:ℝ)) =
      (Real.exp (-t/4):ℂ) * Complex.exp (-s*t) := by
    rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    unfold delay
    push_cast
    rw [hw]
    ring
  unfold delay at he ⊢
  push_cast at he ⊢
  linear_combination ((1/2:ℂ) * (1 - t/2 + Complex.log n)) * he

lemma terms_tsum {s w : ℂ} (hw : w = 1/2+2*s) (hw' : 1 < w.re) (t : ℝ) :
    (∑' n : ℕ, term w n t) = (source t : ℂ) * Complex.exp (-s*t) := by
  rw [tsum_eq_sum (s:=terms t) (fun _ hn => term_zero hw' hn)]
  by_cases ht : 0 ≤ t
  · rw [source_as_sum ht,Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn => term_value hw hn
  · have hempty : terms t = ∅ := Finset.eq_empty_of_forall_notMem fun n hn =>
      ht ((delay_nonneg n).trans (mem_terms.mp hn).2)
    simp [hempty,source,ht]

lemma term_integrable {w : ℂ} (hw : 0 < w.re) (n : ℕ) : Integrable (term w n) :=
  ((atom_int hw).comp_sub_right (delay n)).const_mul _

lemma absolute_summable {w : ℂ} (hw : 1 < w.re) :
    Summable (fun n => ∫ t, ‖term w n t‖) := by
  have h := (Complex.summable_one_div_nat_cpow.mpr hw).norm.mul_right
    (∫ x, ‖atom w x‖)
  have he : ∀ n, (∫ t, ‖term w n t‖) = ‖1/(n : ℂ)^w‖ * ∫ x, ‖atom w x‖ := by
    intro n
    simp only [term, norm_mul, integral_const_mul]
    rw [integral_sub_right_eq_self (fun x => ‖atom w x‖) (delay n)]
  simp_rw [he]
  exact h

theorem q_euler {s w : ℂ} (hw : w = 1/2+2*s) (hw' : 1 < w.re) :
    Q s = (w-1)/w^2 * riemannZeta w := by
  have hp : 0 < w.re := by linarith
  have he : ∀ n : ℕ, (∫ t, term w n t) = 1/(n:ℂ)^w * ((w-1)/w^2) := by
    intro n
    unfold term
    rw [integral_const_mul, integral_sub_right_eq_self, atom_value hp]
  rw [Q,half,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by simp [source, show ¬0 ≤ t from ht])]
  simp_rw [← terms_tsum hw hw']
  rw [← integral_tsum_of_summable_integral_norm (term_integrable hp) (absolute_summable hw')]
  simp_rw [he]
  rw [tsum_mul_right, ← zeta_eq_tsum_one_div_nat_cpow hw', mul_comm]

def sourceMeasure : Measure ℝ :=
  half.withDensity fun t => ENNReal.ofReal (source t)

lemma q_mgf (s : ℂ) : Q s = complexMGF id sourceMeasure (-s) := by
  rw [complexMGF,sourceMeasure,integral_withDensity_eq_integral_toReal_smul
    source_measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [Q,id_eq,ENNReal.toReal_ofReal (source_nonneg _), Complex.real_smul]

lemma exp_integrable {a : ℝ} (ha : a < 1/4) :
    Integrable (fun t : ℝ => source t * Real.exp (a*t)) half := by
  have h := negative_interior (show a-1/4 < 0 by linarith)
  have h1 := integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet h 1
  have h0 := integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet h 0
  simp only [id_eq,pow_zero,pow_one,one_mul] at h0 h1
  have hm : Measurable (fun t => source t * Real.exp (a*t)) :=
    source_measurable.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  refine (h0.add h1).mono' hm.aestronglyMeasurable ?_
  apply ae_restrict_of_forall_mem measurableSet_Ici
  intro t ht
  have ht0 : 0 ≤ t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (source_nonneg _) (Real.exp_pos _).le)]
  refine (mul_le_mul_of_nonneg_right (source_bounds ht0).2 (Real.exp_pos (a*t)).le).trans ?_
  have he : Real.exp (-t/4) * Real.exp (a*t) = Real.exp ((a-1/4)*t) := by
    rw [← Real.exp_add,show -t/4+a*t=(a-1/4)*t by ring]
  simp only [Pi.add_apply, abs_of_nonneg ht0]
  rw [show (1/2 : ℝ) * Real.exp (-t/4) * (1+t/2) * Real.exp (a*t) =
    (1/2 + t/4) * (Real.exp (-t/4) * Real.exp (a*t)) by ring, he, ← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

lemma source_interior {a : ℝ} (ha : a < 1/4) :
    a ∈ interior (integrableExpSet id sourceMeasure) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [gt_mem_nhds ha] with b hb
  change Integrable (fun t : ℝ => Real.exp (b*t)) sourceMeasure
  rw [sourceMeasure, integrable_withDensity_iff_integrable_smul'
    source_measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (source_nonneg _),smul_eq_mul]
  exact exp_integrable hb

theorem q_analytic {s : ℂ} (hs : -1/4 < s.re) : AnalyticAt ℂ Q s := by
  have hm : AnalyticAt ℂ (complexMGF id sourceMeasure) (-s) :=
    analyticOnNhd_complexMGF (-s) (source_interior (by rw [neg_re]; linarith))
  have he : Q = complexMGF id sourceMeasure ∘ (fun s : ℂ => -s) := funext q_mgf
  rw [he]
  exact hm.comp (analyticAt_id.neg)

def completedRead (z : ℂ) :=
  ((1/2 + z)^3 * Complex.Gammaℝ (1/2 + z) / 4) * Q (z/2)

lemma gamma_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hpi : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have h1 : DifferentiableAt ℂ (fun x : ℂ => (Real.pi:ℂ)^(-x/2)) s :=
    (((differentiableAt_id (𝕜:=ℂ) (x:=s)).neg).div_const 2).const_cpow (Or.inl hpi)
  have h2 : DifferentiableAt ℂ (fun x : ℂ => Complex.Gamma (x/2)) s := by
    have hg := Complex.differentiableAt_Gamma (s/2) (fun n h => by
      have hr := congrArg Complex.re h
      simp only [Complex.div_ofNat_re,Complex.neg_re,Complex.natCast_re] at hr
      linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact hg.comp s (differentiableAt_id.div_const 2)
  exact h1.mul h2

lemma completed_analytic :
    AnalyticOnNhd ℂ completedRead {z : ℂ | -1/2 < z.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  have hz' : -1/2 < z.re := hz
  have hw : 0 < (1/2+z).re := by
    rw [Complex.add_re, Complex.div_ofNat_re,Complex.one_re]; linarith
  have hu : -1/4 < (z/2).re := by rw [Complex.div_ofNat_re]; linarith
  have he : DifferentiableAt ℂ (fun z : ℂ => 1/2+z) z :=
    differentiableAt_const _ |>.add differentiableAt_id
  have hd : DifferentiableAt ℂ (fun z : ℂ => z/2) z :=
    (differentiableAt_id (𝕜:=ℂ) (x:=z)).div_const 2
  have hq := (q_analytic hu).differentiableAt.comp z hd
  exact ((((he.pow 3).mul ((gamma_diff hw).comp z he)).div_const 4).mul hq).differentiableWithinAt

theorem center_eq_tail {z : ℂ} (hz : 1/2 < z.re) :
    centerXi z = completedRead z := by
  let w : ℂ := 1/2 + z
  have h1 : 1 < w.re := by
    unfold w
    rw [Complex.add_re,Complex.div_ofNat_re,Complex.one_re]
    linarith
  have hne : w ≠ 1 := by intro h; rw [h,Complex.one_re] at h1; exact lt_irrefl _ h1
  have h0 := Complex.ne_zero_of_one_lt_re h1
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos (show 0 < w.re by linarith)
  have he : centerXi z = w * (w-1) * completedRiemannZeta w / 4 := by
    have h := centerXi_eq_completed h0 hne
    rwa [show w-1/2=z by unfold w; ring] at h
  rw [he]
  change _ = w^3 * Gammaℝ w / 4 * Q (z/2)
  rw [q_euler (s:=z/2) (w:=w) (by unfold w;ring) h1,riemannZeta_def_of_ne_zero h0]
  field_simp

/-- The Euler half-plane identity propagates to the entire strip required by
the time reflection construction, including the removable point 1/2. -/
theorem center_eq {z : ℂ} (hz : -1/2 < z.re) :
    centerXi z = ((1/2 + z)^3 * Complex.Gammaℝ (1/2 + z) / 4) * Q (z/2) := by
  refine (centerXi_analytic.mono (subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
    completed_analytic (convex_halfSpace_re_gt _).isPreconnected
    (z₀:=1) (by change -1/2 < (1:ℂ).re; norm_num)
    ?_ (show z ∈ {w : ℂ | -1/2 < w.re} from hz)
  filter_upwards [continuous_re.continuousAt.eventually
    (lt_mem_nhds (by norm_num : 1/2 < (1:ℂ).re))] with w hw
  exact center_eq_tail hw

#print axioms HPGen.Laplace.q_euler
#print axioms HPGen.Laplace.center_eq

end HPGen.Laplace
