import HPGenParseval
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.DiscreteSubset
noncomputable section
open Complex Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace HPGen
open Layers


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : ℝ → E} {m : ℝ → ℂ}


def raw (v : ℝ → E) (z : ℂ) :=
  ((‖v 0‖^2:ℝ) * z - logDeriv centerXi z) / z^2

theorem raw_real (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {x : ℝ} (hx : 0 < x) :
    (x:ℂ) * raw v x = ((‖v 0‖^2 - ‖v x‖^2 : ℝ) : ℂ) := by
  have hxx : m x = (x:ℂ) * ((‖v x‖^2 : ℝ) : ℂ) := by
    have he := h x x
    rw [← two_mul, ← two_mul, mul_assoc] at he
    rw [← mul_left_cancel₀ two_ne_zero he, inner_self_eq_norm_sq_to_K, ofReal_pow]
    rfl
  have hh : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [raw, xi_log_readout h ht hc hz hr (z := x) hx, graphCoeff_real h ht hc hz h.zero_value,
    hxx, ofReal_sub]
  field_simp

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem raw_odd (v : ℝ → E) (z : ℂ) : raw v (-z) = -raw v z := by
  have he := logDeriv_comp_neg centerXi z
  simp only [centerXi_even] at he
  have hc : logDeriv centerXi (-z) = - logDeriv centerXi z := by rw [he,neg_neg]
  rw [raw, hc, raw, neg_sq, ← neg_div]
  ring

theorem raw_eq (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {z : ℂ} (hp : 0 < z.re) : raw v z = graphReadout v z := by
  have hn : z ≠ 0 := by intro e; rw [e,zero_re] at hp; exact lt_irrefl _ hp
  rw [raw, xi_log_readout h ht hc hz hr hp, graphCoeff, inner_self_eq_norm_sq_to_K, ofReal_pow]
  change (((‖v 0‖:ℂ)^2 * z - ((‖v 0‖:ℂ)^2 * z - z^2 * graphReadout v z)) / z^2) = _
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]

theorem raw_bound (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {z : ℂ} (hp : z.re ≠ 0) : |z.re| * ‖raw v z‖ ≤ ‖v 0‖^2 := by
  have hb (w : ℂ) (hw : 0 < w.re) : |w.re| * ‖raw v w‖ ≤ ‖v 0‖^2 := by
    rw [raw_eq h ht hc hz hr hw, graphReadout]
    have ha := pencil_coercive h w (solveGraph v w (v 0))
    rw [solveGraph_spec h ht hc hw.ne'] at ha
    apply (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg w.re)).trans
    rw [mul_left_comm, pow_two]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
  rcases hp.lt_or_gt with hl|hg
  · simpa only [neg_re, abs_neg, raw_odd, norm_neg] using hb (-z) (by simpa using hl)
  exact hb _ hg

theorem raw_zero_residue (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x) :
    Tendsto (fun z => (z-0)*raw v z) (𝓝[≠] 0) (𝓝 0) := by
  let g (z : ℂ) := ((‖v 0‖^2:ℝ):ℂ) * z - logDeriv centerXi z
  have hf := centerXi_analytic 0 (mem_univ _)
  have hg : DifferentiableAt ℂ g 0 :=
    ((differentiableAt_const _).mul differentiableAt_id).sub
      (hf.deriv.differentiableAt.div hf.differentiableAt (center_nonzero_from_graph h ht hc hz hr))
  have h0 : g 0 = 0 := by
    have he := logDeriv_comp_neg centerXi 0
    simp only [centerXi_even, neg_zero] at he
    have h2 : 2 * logDeriv centerXi 0 = 0 := by
      rw [two_mul, ← eq_neg_iff_add_eq_zero]
      exact he
    simp [g,(mul_eq_zero.mp h2).resolve_left two_ne_zero]
  have hh : Tendsto (fun z => (z-0)*raw v z) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
    apply (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz'
    have hn : z ≠ 0 := hz'
    rw [slope_def_field, h0, sub_zero, sub_zero, raw]
    unfold g
    field_simp
  have ht0 : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ofReal_ne_zero.mpr (show 0 < ε from hε).ne'
  have hu : deriv g 0 = 0 := by
    apply tendsto_nhds_unique (hh.comp ht0)
    have hv : Continuous (fun x : ℝ => ((‖v 0‖^2 - ‖v x‖^2 : ℝ) : ℂ)) := by fun_prop
    have hv0 := (hv.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [sub_self,ofReal_zero] at hv0
    apply hv0.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [Function.comp_apply, sub_zero] using (raw_real h ht hc hz hr (x := x) hx).symm
  rwa [hu] at hh


theorem raw_residue (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {t : ℝ} (hnt : t ≠ 0) :
    Tendsto (fun z => (z - t*I)*raw v z) (𝓝[≠] (t*I)) (𝓝 (readoutMass v t : ℂ)) := by
  let a := (t:ℂ) * I
  have hn : a ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hnt) I_ne_zero
  have ht0 : Tendsto (fun z : ℂ => z) (𝓝[≠] a) (𝓝 a) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hres := analytic_log_residue (centerXi_analytic a (mem_univ _)) (xi_finite_order a)
  have hl := (((ht0.sub_const a).mul (ht0.const_mul ((‖v 0‖^2:ℝ):ℂ))).sub hres).div
    (ht0.pow 2) (pow_ne_zero _ hn)
  rw [sub_self, zero_mul, zero_sub, show a^2 = -(t:ℂ)^2 by simp [a, mul_pow],
    neg_div_neg_eq] at hl
  rw [readoutMass_eq h ht hc hz hr hnt, ofReal_div, ofReal_pow, ofReal_natCast]
  apply hl.congr'
  exact Eventually.of_forall fun z => by dsimp only [raw,a,Pi.div_apply]; ring

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem raw_diff (v : ℝ → E) {z : ℂ} (hz : z ≠ 0) (hf : centerXi z ≠ 0) :
    DifferentiableAt ℂ (raw v) z := by
  have he := centerXi_analytic z (mem_univ _)
  unfold raw
  refine DifferentiableAt.fun_div ?_ (differentiableAt_id.fun_pow 2) (pow_ne_zero _ hz)
  exact ((differentiableAt_const _).mul differentiableAt_id).sub
    (he.deriv.differentiableAt.div he.differentiableAt hf)

end HPGen
