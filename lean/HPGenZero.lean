import HPGenGraph
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
noncomputable section
open Complex Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
namespace HPGen


/-- Real densely accumulating data on one half-plane determine the entire
cross-multiplied resolvent identity there. -/
theorem continue_real {U : Set ℂ} (hu : IsPreconnected U) {a : ℝ} (ha : (a : ℂ) ∈ U)
    {F B : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F univ) (hb : AnalyticOnNhd ℂ B U)
    (hr : ∀ x : ℝ, deriv F x = B x * F x) :
    EqOn (deriv F) (B * F) U := by
  have ht : Tendsto ofReal (𝓝[≠] a) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun e => hx (ofReal_injective e)
  exact (hf.deriv.mono (subset_univ U)).eqOn_of_preconnected_of_frequently_eq
    (hb.mul (hf.mono (subset_univ U))) hu ha (ht.frequently (Frequently.of_forall hr))

/-- A scalar holomorphic first-order equation on an open set cannot
support a zero of a nonzero entire solution. -/
theorem ode_nonzero {U : Set ℂ} (hu : IsOpen U)
    {F B : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F univ) {base : ℂ} (h0 : F base ≠ 0)
    (hb : AnalyticOnNhd ℂ B U) (he : EqOn (deriv F) (B * F) U)
    {z : ℂ} (hz : z ∈ U) : F z ≠ 0 := by
  intro hzero
  have he' : deriv F =ᶠ[𝓝 z] B * F := Filter.mem_of_superset (hu.mem_nhds hz)
    (fun _ hx => he hx)
  have hle : analyticOrderAt F z ≤ analyticOrderAt (deriv F) z := by
    rw [analyticOrderAt_congr he', analyticOrderAt_mul (hb z hz) (hf z (mem_univ _))]
    exact le_add_self
  have ht : analyticOrderAt F z = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr ?_
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (analyticOrderAt_deriv_ge_iff (hf z (mem_univ _)) hzero).mp (ih.trans hle)
  have hie : F =ᶠ[𝓝 z] fun _ => 0 := analyticOrderAt_eq_top.mp ht
  exact h0 (hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ z) hie (mem_univ base))

/-- An analytic scalar readout on the two open half-planes suffices.
There is no division by the entire function and no restriction to simple zeros. -/
theorem zero_of_real_eq {F B : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F univ) (h0 : F 0 ≠ 0)
    (hb : ∀ z : ℂ, z.re ≠ 0 → DifferentiableAt ℂ B z)
    (hr : ∀ x : ℝ, deriv F x = B x * F x)
    {z : ℂ} (hz : z.re ≠ 0) : F z ≠ 0 := by
  rcases hz.lt_or_gt with hl|hg
  · have hb' : AnalyticOnNhd ℂ B {w : ℂ | w.re < 0} :=
      DifferentiableOn.analyticOnNhd
        (fun w hw => (hb w (ne_of_lt hw)).differentiableWithinAt) (isOpen_re_lt 0)
    exact ode_nonzero (isOpen_re_lt 0) hf h0 hb'
      (continue_real (convex_halfSpace_re_lt 0).isPreconnected (a := -1)
        (by simp) hf hb' hr) hl
  · have hb' : AnalyticOnNhd ℂ B {w : ℂ | 0 < w.re} :=
      DifferentiableOn.analyticOnNhd
        (fun w hw => (hb w (ne_of_gt hw)).differentiableWithinAt) (isOpen_re_gt 0)
    exact ode_nonzero (isOpen_re_gt 0) hf h0 hb'
      (continue_real (convex_halfSpace_re_gt 0).isPreconnected (a := 1)
        (by simp) hf hb' hr) hg


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {v : ℝ → E} {m : ℝ → ℂ}

def firstCoord (v : ℝ → E) : G v →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ E E).comp (G v).subtypeL

def lastCoord (v : ℝ → E) : G v →L[ℂ] E :=
  (ContinuousLinearMap.snd ℂ E E).comp (G v).subtypeL

/-- The closed-graph pencil for the resolvent of iA. -/
def pencil (v : ℝ → E) (z : ℂ) : G v →L[ℂ] E :=
  z • firstCoord v - I • lastCoord v

theorem pencil_apply (z : ℂ) (p : G v) :
    pencil v z p = z • p.val.1 - I • p.val.2 := rfl

theorem pencil_coercive (h : Fits v m) (z : ℂ) (p : G v) :
    |z.re| * ‖p.val.1‖ ≤ ‖pencil v z p‖ := by
  have hIm : (⟪p.val.1,p.val.2⟫_ℂ).im = 0 := by
    have ha : conj ⟪p.val.1,p.val.2⟫_ℂ = ⟪p.val.1,p.val.2⟫_ℂ :=
      (inner_conj_symm _ _).trans (symGraph h p.property p.property)
    have hb := congrArg Complex.im ha
    rw [conj_im] at hb
    linarith
  have hr : (⟪p.val.1,pencil v z p⟫_ℂ).re = z.re * ‖p.val.1‖ ^ 2 := by
    rw [pencil_apply, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp [mul_re, pow_two, hIm]
  by_cases hx : p.val.1 = 0
  · simp [hx]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp
  have hb := (abs_re_le_norm ⟪p.val.1,pencil v z p⟫_ℂ).trans
    (norm_inner_le_norm _ _)
  rw [hr, abs_mul, abs_of_nonneg (sq_nonneg ‖p.val.1‖)] at hb
  nlinarith

theorem pencil_lower (h : Fits v m) {z : ℂ} (hRe : z.re ≠ 0) :
    ∃ K : ℝ≥0, AntilipschitzWith K (pencil v z) := by
  let a := |z.re|⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨⟨a + (‖z‖ * a + 1), by positivity⟩, (pencil v z).antilipschitz_of_bound ?_⟩
  intro p
  have h1 : ‖p.val.1‖ ≤ a * ‖pencil v z p‖ :=
    (le_inv_mul_iff₀ (abs_pos.mpr hRe)).mpr (pencil_coercive h z p)
  have h2 : ‖p.val.2‖ ≤ (‖z‖ * a + 1) * ‖pencil v z p‖ := by
    calc
      _ = ‖z • p.val.1 - pencil v z p‖ := by
        rw [pencil_apply, sub_sub_cancel, norm_smul, norm_I, one_mul]
      _ ≤ ‖z • p.val.1‖ + ‖pencil v z p‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_smul, add_mul, one_mul, mul_assoc]
        exact add_le_add_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) _
  change ‖p.val‖ ≤ (a + (‖z‖ * a + 1)) * _
  rw [Prod.norm_def, add_mul]
  exact max_le (h1.trans (le_add_of_nonneg_right (by positivity)))
    (h2.trans (le_add_of_nonneg_left (by positivity)))

variable [CompleteSpace E]

local instance completeGraph (v : ℝ → E) : CompleteSpace (G v) :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

theorem pencil_invertible (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {z : ℂ} (hRe : z.re ≠ 0) : (pencil v z).IsInvertible := by
  obtain ⟨_, ha⟩ := pencil_lower h hRe
  let M := LinearMap.range (pencil v z).toLinearMap
  have hm : IsClosed (M : Set E) := ha.isClosed_range (pencil v z).uniformContinuous
  let _ : CompleteSpace M := hm.isComplete.completeSpace_coe
  have hM : M = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    refine eq_bot_iff.mpr ?_
    intro w hw
    have hpair : (w, (I * conj z) • w) ∈ G v := by
      rw [← graph_maximal h ht hc, Submodule.mem_adjoint_iff]
      intro a b hab
      have he := (M.mem_orthogonal w).mp hw _ ⟨⟨(a,b),hab⟩,rfl⟩
      change ⟪z • a - I • b, w⟫_ℂ = 0 at he
      rw [inner_sub_left, inner_smul_left, inner_smul_left, conj_I] at he
      change ⟪b,w⟫_ℂ - ⟪a,(I * conj z) • w⟫_ℂ = 0
      rw [inner_smul_right]
      linear_combination -I * he + ⟪b,w⟫_ℂ * Complex.I_sq
    have hp := pencil_coercive h (-conj z) ⟨_,hpair⟩
    change |(-conj z).re| * ‖w‖ ≤ ‖(-conj z) • w - I • ((I * conj z) • w)‖ at hp
    rw [smul_smul, ← mul_assoc, I_mul_I, neg_one_mul, sub_self, norm_zero,
      neg_re, conj_re, abs_neg] at hp
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hp (abs_pos.mpr hRe))
  exact ⟨ContinuousLinearEquiv.ofBijective (pencil v z)
    (LinearMap.ker_eq_bot.mpr ha.injective) hM,rfl⟩


/-- The full graph resolvent. Outside the proven invertibility set the
totalized inverse has no role in the construction. -/
def solveGraph (v : ℝ → E) (z : ℂ) : E →L[ℂ] (G v) := (pencil v z).inverse

def graphReadout (v : ℝ → E) (z : ℂ) : ℂ :=
  ⟪v 0,firstCoord v (solveGraph v z (v 0))⟫_ℂ

def graphCoeff (v : ℝ → E) (z : ℂ) : ℂ :=
  ⟪v 0,v 0⟫_ℂ * z - z^2 * graphReadout v z

theorem solveGraph_spec (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {z : ℂ} (hRe : z.re ≠ 0) (w : E) : pencil v z (solveGraph v z w) = w :=
  ((pencil_invertible h ht hc hRe).inverse_apply_eq.mp rfl).symm

private theorem affine_holomorphic {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (a b : H) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => w • a - b) z :=
  (differentiableAt_id.smul_const a).fun_sub (differentiableAt_const b)

theorem solveGraph_holomorphic (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {z : ℂ} (hRe : z.re ≠ 0) : DifferentiableAt ℂ (solveGraph v) z := by
  have hd : DifferentiableAt ℂ (pencil v) z :=
    affine_holomorphic (H := (G v →L[ℂ] E)) (firstCoord v) (I • lastCoord v) z
  have hi := ((pencil_invertible h ht hc hRe).contDiffAt_map_inverse
    (n := 1)).differentiableAt one_ne_zero
  exact hi.comp _ hd

theorem graphReadout_holomorphic (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {z : ℂ} (hRe : z.re ≠ 0) : DifferentiableAt ℂ (graphReadout v) z := by
  have hd := (solveGraph_holomorphic h ht hc hRe).clm_apply (differentiableAt_const (v 0))
  exact ((innerSL ℂ (v 0)).differentiableAt).comp z ((firstCoord v).differentiableAt.comp z hd)

theorem graphCoeff_holomorphic (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {z : ℂ} (hRe : z.re ≠ 0) : DifferentiableAt ℂ (graphCoeff v) z :=
  ((differentiableAt_const _).mul differentiableAt_id).sub
    ((differentiableAt_id.pow 2).mul (graphReadout_holomorphic h ht hc hRe))

theorem graphReadout_real (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0)) (hm : m 0 = 0) {x : ℝ} (hx : x ≠ 0) :
    graphReadout v x = ⟪v 0,v 0⟫_ℂ / (x : ℂ) - m x / (x : ℂ)^2 := by
  obtain ⟨p,hp,hx',he⟩ := real_readout h ht hz hm x hx
  rw [graph_exact h ht hz] at hp
  have hinv := pencil_invertible h ht hc (z := x) hx
  have heq : solveGraph v x (v 0) = ⟨p,hp⟩ := hinv.inverse_apply_eq.mpr hx'.symm
  unfold graphReadout
  rw [heq]
  exact he

theorem graphCoeff_real (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0)) (hm : m 0 = 0) (x : ℝ) :
    graphCoeff v x = m x := by
  by_cases hx : x = 0
  · simp [hx, graphCoeff, hm]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [graphCoeff, graphReadout_real h ht hc hz hm hx]
  field_simp
  ring

/-- A full real Gram field, with cross-multiplied entire data on the real
axis, excludes every zero in both open half-planes. -/
theorem no_off_axis (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0)) (hm : m 0 = 0)
    {F : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F univ) (h0 : F 0 ≠ 0)
    (hreal : ∀ x : ℝ, deriv F x = m x * F x) {z : ℂ} (hRe : z.re ≠ 0) :
    F z ≠ 0 := by
  apply zero_of_real_eq (B := graphCoeff v) hf h0
    (fun _ hw => graphCoeff_holomorphic h ht hc hw) _ hRe
  intro x
  rw [graphCoeff_real h ht hc hz hm, hreal]

#print axioms HPGen.pencil_invertible
#print axioms HPGen.solveGraph_holomorphic
#print axioms HPGen.no_off_axis


/-- Only data on the real Euler tail are needed for even entire functions.
This does not require nonvanishing at the center or real-axis division. -/
theorem no_off_axis_of_tail (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0)) (hm : m 0 = 0)
    {F : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F univ)
    {base : ℂ} (h0 : F base ≠ 0) (hEven : ∀ z, F (-z) = F z)
    (hr : ∀ x : ℝ, 1/2 < x → deriv F x = m x * F x)
    {z : ℂ} (hRe : z.re ≠ 0) : F z ≠ 0 := by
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
      deriv F x = graphCoeff v x * F x := by
    have he : ∀ᶠ (x : ℝ) in 𝓝 1, 1/2 < x := Ioi_mem_nhds (by norm_num)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with x hx
    rw [graphCoeff_real h ht hc hz hm, hr x hx]
  have he : EqOn (deriv F) (graphCoeff v * F) {w : ℂ | 0 < w.re} :=
    (hf.deriv.mono (subset_univ _)).eqOn_of_preconnected_of_frequently_eq
      (hb.mul (hf.mono (subset_univ _))) (convex_halfSpace_re_gt 0).isPreconnected
      (z₀ := ((1:ℝ):ℂ)) (by simp) (ht'.frequently ha.frequently)
  have hn : ∀ w : ℂ, 0 < w.re → F w ≠ 0 :=
    fun _ hw => ode_nonzero (isOpen_re_gt 0) hf h0 hb he hw
  rcases hRe.lt_or_gt with hl|hg
  · rw [← hEven z]
    exact hn (-z) (by simpa using hl)
  exact hn z hg
#print axioms HPGen.no_off_axis_of_tail

end HPGen
