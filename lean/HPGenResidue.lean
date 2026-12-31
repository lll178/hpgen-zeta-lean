import HPGenXi
import Mathlib.Analysis.Calculus.LogDeriv

/-! The coefficient of the resolvent pole is obtained from the analytic order,
including at multiple zeros. No list of zeros is involved. -/
noncomputable section
open Complex Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace HPGen

theorem analytic_log_residue {F : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ F a)
    (hfin : analyticOrderAt F a ≠ ⊤) :
    Tendsto (fun z => (z - a) * logDeriv F z)
      (𝓝[≠] a) (𝓝 (analyticOrderNatAt F a : ℂ)) := by
  let n := analyticOrderNatAt F a
  obtain ⟨g,hg,hg0,he⟩ := hf.analyticOrderAt_ne_top.mp hfin
  have ht : Tendsto (fun z => (z - a) * logDeriv g z) (𝓝 a) (𝓝 0) := by
    have hlog : ContinuousAt (logDeriv g) a := hg.deriv.continuousAt.div hg.continuousAt hg0
    simpa using! ((continuousAt_id.sub (continuousAt_const (y := a))).mul hlog).tendsto
  have hh : Tendsto (fun z => (n:ℂ) + (z-a) * logDeriv g z)
      (𝓝[≠] a) (𝓝 (n:ℂ)) := by
    simpa using (tendsto_const_nhds (x := (n:ℂ))).add (ht.mono_left nhdsWithin_le_nhds)
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (logDeriv_congr_nhds he),
    nhdsWithin_le_nhds hg.eventually_analyticAt,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0)] with z hz hzF hd hn
  have ha : z - a ≠ 0 := sub_ne_zero.mpr hz
  have hs : DifferentiableAt ℂ (fun w => w - a) z := by fun_prop
  change logDeriv F z = logDeriv (fun w => (w-a)^n * g w) z at hzF
  rw [hzF, logDeriv_fun_mul (f := fun w : ℂ => (w - a)^n) (g := g) z (pow_ne_zero _ ha) hn (hs.pow n) hd.differentiableAt,
    logDeriv_fun_pow hs n, mul_add]
  simp only [logDeriv_apply, deriv_sub_const, deriv_id'']
  field_simp

theorem xi_finite_order (z : ℂ) : analyticOrderAt centerXi z ≠ ⊤ := by
  intro hz
  have he : centerXi =ᶠ[𝓝 z] fun _ => 0 := analyticOrderAt_eq_top.mp hz
  have hq := centerXi_analytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ z) he (mem_univ (1/2))
  rw [centerXi_anchor] at hq
  norm_num at hq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : ℝ → E} {m : ℝ → ℂ}

theorem xi_log_readout (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {z : ℂ} (hpos : 0 < z.re) :
    logDeriv centerXi z = graphCoeff v z := by
  have hb : AnalyticOnNhd ℂ (graphCoeff v) {w : ℂ | 0 < w.re} :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (graphCoeff_holomorphic h ht hc (z := w)
        (ne_of_gt hw)).differentiableWithinAt) (isOpen_re_gt 0)
  have ht' : Tendsto ofReal (𝓝[≠] (1:ℝ)) (𝓝[≠] ((1:ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => hx (ofReal_injective e)
  have ha : ∀ᶠ (x : ℝ) in 𝓝[≠] 1,
      deriv centerXi x = graphCoeff v x * centerXi x := by
    have he : ∀ᶠ (x : ℝ) in 𝓝 1, 1/2 < x := Ioi_mem_nhds (by norm_num)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with x hx
    rw [graphCoeff_real h ht hc hz h.zero_value, hr x hx]
  have he : EqOn (deriv centerXi) (graphCoeff v * centerXi) {w : ℂ | 0 < w.re} :=
    (centerXi_analytic.deriv.mono (subset_univ _)).eqOn_of_preconnected_of_frequently_eq
      (hb.mul (centerXi_analytic.mono (subset_univ _))) (convex_halfSpace_re_gt 0).isPreconnected
      (z₀ := ((1:ℝ):ℂ)) (by simp) (ht'.frequently ha.frequently)
  rw [logDeriv_apply, he hpos, Pi.mul_apply,
      mul_div_cancel_right₀ _ (centerXi_ne_off_axis h ht hc hz h.zero_value hr hpos.ne')]

/-- At every nonzero height the right boundary readout gives the
analytic multiplicity divided by the square of the height. -/
theorem readout_residue (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {t : ℝ} (hnt : t ≠ 0) :
    Tendsto (fun ε : ℝ => (ε:ℂ) * graphReadout v (ε + t * I)) (𝓝[>] 0)
      (𝓝 ((analyticOrderNatAt centerXi (t * I) : ℂ) / (t:ℂ)^2)) := by
  let a := (t:ℂ) * I
  let n := analyticOrderNatAt centerXi a
  have ht0 : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have ha : Tendsto (fun ε : ℝ => (ε:ℂ) + a) (𝓝[>] 0) (𝓝 a) := by
    simpa using ht0.add_const a
  have ha' : Tendsto (fun ε : ℝ => (ε:ℂ) + a) (𝓝[>] 0) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ha, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε he
    simp [show ε ≠ 0 from (show 0 < ε from he).ne']
  have hres : Tendsto (fun ε : ℝ => (ε:ℂ) * logDeriv centerXi (ε + a))
      (𝓝[>] 0) (𝓝 (n:ℂ)) := by
    simpa [Function.comp_def, n] using
      (analytic_log_residue (centerXi_analytic a (mem_univ _)) (xi_finite_order a)).comp ha'
  have hne : a ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hnt) I_ne_zero
  have hl := ((ht0.mul (ha.const_mul ⟪v 0,v 0⟫_ℂ)).sub hres).div
    (ha.pow 2) (pow_ne_zero _ hne)
  have he : (0 * (⟪v 0,v 0⟫_ℂ * a) - (n:ℂ)) / a^2 = (n:ℂ) / (t:ℂ)^2 := by
    rw [zero_mul, zero_sub, show a^2 = -(t:ℂ)^2 by simp [a, mul_pow]]
    exact neg_div_neg_eq _ _
  rw [he] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with ε heps
  have hp : 0 < ((ε:ℂ) + a).re := by simpa [a] using (show 0 < ε from heps)
  have hne' : (ε:ℂ) + a ≠ 0 := by intro e; rw [e, zero_re] at hp; exact lt_irrefl _ hp
  change ((ε:ℂ) * (⟪v 0,v 0⟫_ℂ * (ε + a)) -
    ε * logDeriv centerXi (ε + a)) / ((ε:ℂ) + a)^2 = (ε:ℂ) * graphReadout v (ε + a)
  rw [xi_log_readout h ht hc hz hr hp, graphCoeff]
  field_simp
  ring

/-- The boundary weight is obtained from the resolvent alone. -/
def readoutMass (v : ℝ → E) (t : ℝ) : ℝ :=
  (limUnder (𝓝[>] (0:ℝ)) (fun ε : ℝ => (ε:ℂ) * graphReadout v (ε + t * I))).re

theorem readoutMass_eq (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {t : ℝ} (hnt : t ≠ 0) :
    readoutMass v t = (analyticOrderNatAt centerXi (t * I) : ℝ) / t^2 := by
  unfold readoutMass
  rw [(readout_residue h ht hc hz hr hnt).limUnder_eq, ← ofReal_pow,
    ← ofReal_natCast, ← ofReal_div, ofReal_re]

theorem readoutMass_nonzero (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {t : ℝ} (hnt : t ≠ 0) :
    readoutMass v t ≠ 0 ↔ centerXi (t * I) = 0 := by
  rw [readoutMass_eq h ht hc hz hr hnt, ne_eq, div_eq_zero_iff, Nat.cast_eq_zero,
    or_iff_left (pow_ne_zero 2 hnt)]
  have he : analyticOrderNatAt centerXi (t * I) = 0 ↔
      analyticOrderAt centerXi (t * I) = 0 := by
    rw [← Nat.cast_analyticOrderNatAt (xi_finite_order _), Nat.cast_eq_zero]
  rw [he, (centerXi_analytic _ (mem_univ _)).analyticOrderAt_eq_zero, not_ne_iff]

#print axioms HPGen.readout_residue
#print axioms HPGen.readoutMass_eq
#print axioms HPGen.readoutMass_nonzero
end HPGen

