import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set Complex
open scoped ENNReal NNReal
noncomputable section
namespace HPGen.GammaKernel

/-- The completion multiplier in the centered spectral variable. -/
def W (z : ℂ) : ℂ := (1/2 + z)^3 * Gammaℝ (1/2 + z) / 4

theorem W_ne {z : ℂ} (hz : -(1/2 : ℝ) < z.re) : W z ≠ 0 := by
  have hp : 0 < (1/2 + z).re := by
    rw [add_re]; norm_num; linarith
  have hne : (1/2 + z : ℂ) ≠ 0 := by
    intro he
    rw [he,zero_re] at hp
    exact lt_irrefl _ hp
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hne) (Gammaℝ_ne_zero_of_re_pos hp)) (by norm_num)

def lap (μ : Measure ℝ) (s : ℂ) : ℂ := ∫ t, Complex.exp (-s * (t : ℂ)) ∂μ

abbrev unitMass : Measure ℝ := volume.restrict (Ioc 0 1)

/-- Weighted Beta density before passage to causal time. -/
def betaWeight (a b c x : ℝ) : ℂ :=
  (c : ℂ) * ((x:ℂ) ^ ((a:ℂ)-1) * (1 - (x:ℂ)) ^ ((b:ℂ)-1))

def baseMeasure (a b c : ℝ) : Measure ℝ :=
  unitMass.withDensity (fun x => ENNReal.ofReal ‖betaWeight a b c x‖)

/-- The pushforward t = -log x also handles the endpoint singularity at x = 1.
The parameters a,b are positive, c is the nonnegative amplitude. -/
def betaMeasure (a b c : ℝ) : Measure ℝ :=
  (baseMeasure a b c).map (fun x => -Real.log x)

theorem betaWeight_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    Integrable (betaWeight a b c) unitMass := by
  have hi := Complex.betaIntegral_convergent (u := (a:ℂ)) (v := (b:ℂ)) ha hb
  exact hi.1.integrable.const_mul (c : ℂ)

theorem betaMeasure_finite {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    IsFiniteMeasure (betaMeasure a b c) := by
  have : IsFiniteMeasure (baseMeasure a b c) :=
    isFiniteMeasure_withDensity (betaWeight_integrable ha hb c).norm.lintegral_lt_top.ne
  exact Measure.isFiniteMeasure_map _ _

theorem betaMeasure_causal (a b c : ℝ) :
    ∀ᵐ t ∂betaMeasure a b c, 0 ≤ t := by
  rw [betaMeasure, ae_map_iff (p := fun t : ℝ => 0 ≤ t) (show Measurable (fun x => -Real.log x) from Real.measurable_log.neg).aemeasurable measurableSet_Ici]
  apply ae_iff.mpr
  apply withDensity_absolutelyContinuous
  apply ae_iff.mp
  exact ae_restrict_of_forall_mem measurableSet_Ioc
    (fun _ hx => neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2))

theorem betaWeight_norm {a b c x : ℝ} (hc : 0 ≤ c) (hx : x ∈ Ioc (0 : ℝ) 1) :
    (‖betaWeight a b c x‖ : ℂ) = betaWeight a b c x := by
  let w := c * (x ^ (a-1) * (1-x) ^ (b-1))
  have hx' : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  have hw : 0 ≤ w := mul_nonneg hc (mul_nonneg (Real.rpow_nonneg hx.1.le _)
    (Real.rpow_nonneg hx' _))
  have hw' : betaWeight a b c x = (w : ℂ) := by
    simp only [betaWeight, w, ofReal_mul, ofReal_cpow hx.1.le, ofReal_cpow hx',
      ofReal_sub, ofReal_one]
  rw [hw', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]

/-- Exact Laplace integral without a change-of-variables differentiability
assumption at either singular endpoint. -/
theorem lap_beta {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (s : ℂ) :
    lap (betaMeasure a b c) s = (c:ℂ) * Complex.betaIntegral (s+a) b := by
  have hm := (betaWeight_integrable ha hb c).norm.aestronglyMeasurable.aemeasurable
  rw [lap,betaMeasure,integral_map (show Measurable (fun x => -Real.log x) from Real.measurable_log.neg).aemeasurable
      (show Continuous (fun t : ℝ => Complex.exp (-s * (t:ℂ))) by fun_prop).aestronglyMeasurable,
    baseMeasure, integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc
    (a := (0:ℝ)) (b := 1))] with x hx
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  rw [ENNReal.toReal_ofReal (norm_nonneg _),Complex.real_smul,betaWeight_norm hc hx,
    ofReal_neg, neg_mul_neg, Complex.ofReal_log hx.1.le, mul_comm s _, ← cpow_def_of_ne_zero hx',
    show s + (a:ℂ) - 1 = ((a:ℂ)-1) + s by ring, cpow_add _ _ hx', betaWeight]
  ring


lemma W_twice (u : ℂ) :
    W (2*u - 1/2) = 2 * u^3 * (Real.pi:ℂ)^(-u) * Complex.Gamma u := by
  rw [W, Complex.Gammaℝ_def, show (1:ℂ)/2+(2*u-1/2) = 2*u by ring,
    show -(2*u)/2 = -u by ring, show 2*u/2 = u by ring]
  ring

lemma W_beta {u : ℂ} {h : ℝ} (hu : 0 < u.re) (hh : 0 < h) :
    W (2*u - 1/2) / W (2*(u+h) - 1/2) =
      (1 - (h:ℂ) * (1 / (u+h)))^3 *
        (((Real.pi^h / Real.Gamma h:ℝ) : ℂ) * Complex.betaIntegral u h) := by
  have hpos : 0 < (u+(h:ℂ)).re := by rw [add_re,ofReal_re]; exact add_pos hu hh
  have hne : u + (h:ℂ) ≠ 0 := by
    intro he
    rw [he,zero_re] at hpos
    exact lt_irrefl _ hpos
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (Real.pi : ℂ)^(-u) = (Real.pi : ℂ)^(h : ℂ) * (Real.pi : ℂ)^(-(u+h)) := by
    rw [← cpow_add _ _ hπ, show (h:ℂ) + -(u+h) = -u by ring]
  have hid : 1 - (h:ℂ) * (1 / (u+h)) = u / (u+h) := by field_simp; ring
  have hg : Complex.Gamma (h:ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hh
  rw [W_twice,W_twice,hpow,hid,Complex.betaIntegral_eq_Gamma_mul_div u h hu hh,
    ofReal_div, ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]
  have hp : (Real.pi : ℂ)^(-(u+h)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hπ)
  have hΓ := Complex.Gamma_ne_zero_of_re_pos hpos
  field_simp


/-- All scalar constants of the Gamma factor are in this positive measure. -/
def betaPart (h : ℝ) : Measure ℝ :=
  betaMeasure (1/4-h/2) h (Real.pi ^ h / Real.Gamma h)

/-- One rational factor is the transform of the unit atom minus this measure. -/
def polePart (h : ℝ) : Measure ℝ := betaMeasure (1/4+h/2) 1 h

theorem beta_finite {h : ℝ} (hh : 0 < h) (hs : h < 1/2) :
    IsFiniteMeasure (betaPart h) :=
  betaMeasure_finite (by linarith : 0 < 1/4-h/2) hh _

theorem pole_finite {h : ℝ} (hh : 0 < h) : IsFiniteMeasure (polePart h) :=
  betaMeasure_finite (by linarith : 0 < 1/4+h/2) zero_lt_one _

theorem pole_eval {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 ≤ s.re) :
    lap (polePart h) s = (h:ℂ) * (1 / (s+↑(1/4+h/2 : ℝ))) := by
  have hp : 0 < 1/4+h/2 := by linarith
  have hu : 0 < (s + ↑(1/4+h/2 : ℝ)).re := by
    rw [add_re,ofReal_re]; exact add_pos_of_nonneg_of_pos hs hp
  rw [polePart,lap_beta hp zero_lt_one hh.le,ofReal_one,Complex.betaIntegral_eval_one_right hu]

/-- The *same* two measures work at every frequency and on the boundary. -/
theorem shifted_ratio {h : ℝ} (hh : 0 < h) (hs : h < 1/2) (s : ℂ) (hs' : 0 ≤ s.re) :
    W (2*s-h) / W (2*s+h) = (1 - lap (polePart h) s)^3 * lap (betaPart h) s := by
  have ha : 0 < 1/4-h/2 := by linarith
  have hc : 0 ≤ Real.pi^h / Real.Gamma h :=
    (div_pos (Real.rpow_pos_of_pos Real.pi_pos h) (Real.Gamma_pos_of_pos hh)).le
  have hu : 0 < (s+↑(1/4-h/2 : ℝ)).re := by
    rw [add_re,ofReal_re]; exact add_pos_of_nonneg_of_pos hs' ha
  have he := W_beta hu hh
  rw [show 2*(s+↑(1/4-h/2 : ℝ)) - 1/2 = 2*s-h by push_cast; ring,
    show 2*(s+↑(1/4-h/2 : ℝ)+h) - 1/2 = 2*s+h by push_cast; ring,
    show s+↑(1/4-h/2 : ℝ)+h = s+↑(1/4+h/2 : ℝ) by push_cast; ring] at he
  rw [he, pole_eval hh hs', betaPart, lap_beta ha hh hc]

/-- A finite causal realization of the completion ratio. Compose the first
measure with three copies of the identity minus the second measure. -/
theorem gamma_kernel {h : ℝ} (hh : 0 < h) (hs : h < 1/2) :
    ∃ μ ν : Measure ℝ, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      (∀ᵐ t ∂μ, 0 ≤ t) ∧ (∀ᵐ t ∂ν, 0 ≤ t) ∧
      ∀ s : ℂ, 0 ≤ s.re → W (2*s-h) / W (2*s+h) = (1 - lap ν s)^3 * lap μ s :=
  ⟨betaPart h,polePart h,beta_finite hh hs,pole_finite hh,
    betaMeasure_causal _ _ _,betaMeasure_causal _ _ _,shifted_ratio hh hs⟩

#print axioms gamma_kernel
#print axioms W_ne
end HPGen.GammaKernel

