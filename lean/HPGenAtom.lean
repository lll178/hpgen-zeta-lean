import HPGenResidue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Resolvent inversion for individual atoms of the same unbounded graph.

The proof uses only the graph norm bound and Hilbert orthogonal decomposition.
Abel limits converge in the strong topology, including at non-eigenvalues.
-/
noncomputable section
open Complex Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace HPGen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {v : ℝ → E} {m : ℝ → ℂ}

def poleRange (v : ℝ → E) (t : ℝ) : Submodule ℂ E :=
  LinearMap.range (pencil v (t * I)).toLinearMap

abbrev poleSpace (v : ℝ → E) (t : ℝ) : Submodule ℂ E :=
  (poleRange v t)ᗮ

def abelOp (v : ℝ → E) (t ε : ℝ) : E →L[ℂ] E :=
  (ε:ℂ) • (firstCoord v).comp (solveGraph v (ε + t * I))

theorem abel_apply (t ε : ℝ) (w : E) :
    abelOp v t ε w = (ε:ℂ) • (solveGraph v (ε + t * I) w).val.1 := rfl

variable [CompleteSpace E]

theorem mem_poleSpace (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) (w : E) : w ∈ poleSpace v t ↔ (w, (t:ℂ) • w) ∈ G v := by
  have e (p : G v) :
      ⟪pencil v (t * I) p,w⟫_ℂ =
        I * (⟪p.val.2,w⟫_ℂ - ⟪p.val.1,(t:ℂ) • w⟫_ℂ) := by
    rw [pencil_apply, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_right, map_mul, conj_ofReal, conj_I]
    ring
  constructor
  · intro hw
    rw [← graph_maximal h ht hc, Submodule.mem_adjoint_iff]
    intro a b hp
    apply (mul_eq_zero.mp (show I * (⟪b,w⟫_ℂ - ⟪a,(t:ℂ) • w⟫_ℂ) = 0 from ?_)).resolve_left
      I_ne_zero
    rw [← e ⟨(a,b),hp⟩]
    exact ((poleRange v t).mem_orthogonal w).mp hw _ ⟨_,rfl⟩
  · intro hw
    apply ((poleRange v t).mem_orthogonal w).mpr
    rintro _ ⟨p,rfl⟩
    change ⟪pencil v (t * I) p,w⟫_ℂ = 0
    rw [e, sub_eq_zero.mpr (symGraph h p.property hw), mul_zero]

theorem abel_contraction (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) {ε : ℝ} (he : 0 < ε) (w : E) : ‖abelOp v t ε w‖ ≤ ‖w‖ := by
  have hr : ((ε:ℂ) + t * I).re ≠ 0 := by simpa using he.ne'
  have he' := pencil_coercive h (ε + t * I) (solveGraph v (ε + t * I) w)
  rw [solveGraph_spec h ht hc hr w] at he'
  rw [abel_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  simpa using he'

theorem abel_pencil (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) {ε : ℝ} (he : 0 < ε) (p : G v) :
    abelOp v t ε (pencil v (ε + t * I) p) = (ε:ℂ) • p.val.1 := by
  have hr : ((ε:ℂ) + t * I).re ≠ 0 := by simpa using he.ne'
  have hi := pencil_invertible h ht hc hr
  have heq : solveGraph v (ε + t * I) (pencil v (ε + t * I) p) = p :=
    hi.inverse_apply_eq.mpr rfl
  rw [abel_apply, heq]

theorem abel_fixed (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) {ε : ℝ} (he : 0 < ε) {w : E} (hw : w ∈ poleSpace v t) :
    abelOp v t ε w = w := by
  have hp := (mem_poleSpace h ht hc t w).mp hw
  let p : G v := ⟨(w,(t:ℂ) • w),hp⟩
  have hf : pencil v (ε + t * I) p = (ε:ℂ) • w := by
    change ((ε:ℂ) + t * I) • w - I • ((t:ℂ) • w) = _
    rw [add_smul, smul_smul, mul_comm I, add_sub_cancel_right]
  have hg := abel_pencil h ht hc t he p
  rw [hf, map_smul] at hg
  exact smul_right_injective _ (ofReal_ne_zero.mpr he.ne') hg

theorem abel_range_bound (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) {ε : ℝ} (he : 0 < ε) (p : G v) :
    ‖abelOp v t ε (pencil v (t * I) p)‖ ≤ ε * (2 * ‖p.val.1‖) := by
  have hf : pencil v (t * I) p = pencil v (ε + t * I) p - (ε:ℂ) • p.val.1 := by
    rw [pencil_apply, pencil_apply, add_smul]
    abel
  rw [hf, map_sub, abel_pencil h ht hc t he]
  apply (norm_sub_le _ _).trans
  have ha := abel_contraction h ht hc t he ((ε:ℂ) • p.val.1)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he] at ha ⊢
  linarith


theorem abel_closure_zero (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) {w : E} (hw : w ∈ (poleRange v t).topologicalClosure) :
    Tendsto (fun ε => abelOp v t ε w) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨y,hy,hwy⟩ := Metric.mem_closure_iff.mp
    (show w ∈ closure (poleRange v t : Set E) from hw) (δ/2) (half_pos hδ)
  obtain ⟨p,rfl⟩ := hy
  change dist w (pencil v (t * I) p) < δ/2 at hwy
  rw [dist_eq_norm] at hwy
  have hlim : Tendsto (fun ε : ℝ => ε * (2 * ‖p.val.1‖)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.mul_const (2 * ‖p.val.1‖)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Iio_mem_nhds (half_pos hδ))] with ε hε he
  have h1 := (abel_contraction h ht hc t hε (w - pencil v (t * I) p)).trans_lt hwy
  have h2 := (abel_range_bound h ht hc t hε p).trans_lt he
  rw [map_sub] at h1
  rw [dist_zero_right]
  exact lt_of_le_of_lt (norm_le_norm_sub_add (abelOp v t ε w) (abelOp v t ε (pencil v (t * I) p)))
    (by linarith)

theorem abel_strong (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) (w : E) :
    Tendsto (fun ε => abelOp v t ε w) (𝓝[>] 0) (𝓝 ((poleSpace v t).starProjection w)) := by
  let u := (poleSpace v t).starProjection w
  have hu : u ∈ poleSpace v t := (poleSpace v t).starProjection_apply_mem _
  have hw : w - u ∈ (poleRange v t).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.sub_starProjection_mem_orthogonal (K := poleSpace v t) w
  have hh := (abel_closure_zero h ht hc t hw).add_const u
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [map_sub, abel_fixed h ht hc t hε hu, sub_add_cancel]

theorem readoutMass_projection (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) : readoutMass v t = ‖(poleSpace v t).starProjection (v 0)‖^2 := by
  have hi : Tendsto (fun ε : ℝ => (ε:ℂ) * graphReadout v (ε + t * I)) (𝓝[>] 0)
      (𝓝 ⟪v 0, (poleSpace v t).starProjection (v 0)⟫_ℂ) := by
    apply ((tendsto_const_nhds (x := v 0)).inner (𝕜 := ℂ) (abel_strong h ht hc t (v 0))).congr'
    exact Eventually.of_forall (fun ε => by dsimp only; rw [abel_apply, inner_smul_right]; rfl)
  unfold readoutMass
  rw [hi.limUnder_eq, ← Submodule.inner_starProjection_left_eq_right]
  exact Submodule.re_inner_starProjection_eq_normSq (poleSpace v t) _


theorem pole_detected (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {t : ℝ} {w : E} (hw : w ∈ poleSpace v t) (he : ⟪v 0,w⟫_ℂ = 0) :
    w = 0 := by
  have hp := (mem_poleSpace h ht hc t w).mp hw
  apply total_test ht hc 0
  intro x hx
  have hi := symGraph h (edge_mem v 0 x) hp
  simp only [edge, ofReal_zero, zero_smul, zero_sub, smul_neg, neg_smul, neg_neg,
    inner_smul_left, inner_smul_right, inner_sub_left, he, conj_I, conj_ofReal] at hi
  have hn : (t:ℂ) - I * x ≠ 0 := by
    intro hq
    have hi' := congrArg Complex.im hq
    simp at hi'
    exact hx hi'
  apply (mul_eq_zero.mp (show ((t:ℂ) - I * x) * ⟪v x,w⟫_ℂ = 0 from ?_)).resolve_left hn
  linear_combination hi

/-- The scalar readout detects every eigenspace of the original graph.
This statement is independent of any analytic function. -/
theorem eigen_iff_mass (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) : (∃ w : E, w ≠ 0 ∧ (w,(t:ℂ) • w) ∈ G v) ↔ readoutMass v t ≠ 0 := by
  rw [readoutMass_projection h ht hc]
  constructor
  · rintro ⟨w,hn,hw⟩
    apply pow_ne_zero
    apply norm_ne_zero_iff.mpr
    intro he
    have ho := ((poleSpace v t).starProjection_apply_eq_zero_iff).mp he
    have hw' := (mem_poleSpace h ht hc t w).mpr hw
    exact hn (pole_detected h ht hc hw' (Submodule.inner_left_of_mem_orthogonal hw' ho))
  · intro he
    refine ⟨_,?_,(mem_poleSpace h ht hc t _).mp
      ((poleSpace v t).starProjection_apply_mem (v 0))⟩
    intro hzero
    simp [hzero] at he

theorem graph_eigen_iff_xi (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {t : ℝ} (hnt : t ≠ 0) :
    (∃ w : E, w ≠ 0 ∧ (w,(t:ℂ) • w) ∈ (G v).toLinearPMap.graph) ↔
      centerXi (t * I) = 0 := by
  rw [graph_exact h ht hz, eigen_iff_mass h ht hc, readoutMass_nonzero h ht hc hz hr hnt]


/-- The original graph has multiplicity one before the layer construction. -/
theorem pole_proportional (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {t : ℝ} {w u : E} (hw : w ∈ poleSpace v t) (hn : w ≠ 0) (hu : u ∈ poleSpace v t) :
    ∃ c : ℂ, u = c • w := by
  have hd : ⟪v 0,w⟫_ℂ ≠ 0 := fun he => hn (pole_detected h ht hc hw he)
  refine ⟨⟪v 0,u⟫_ℂ / ⟪v 0,w⟫_ℂ, sub_eq_zero.mp ?_⟩
  apply pole_detected h ht hc ((poleSpace v t).sub_mem hu ((poleSpace v t).smul_mem _ hw))
  rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hd, sub_self]

omit [CompleteSpace E] in
theorem graph_zero_not_eigen (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {w : E} (hw : (w, (0:E)) ∈ G v) : w = 0 := by
  apply total_test ht hc 0
  intro x hx
  have hi := symGraph h (edge_mem v 0 x) hw
  simp only [edge, ofReal_zero, zero_smul, zero_sub, smul_neg, neg_smul, neg_neg,
    inner_smul_left, inner_zero_right, conj_I, conj_ofReal] at hi
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr I_ne_zero))).resolve_left
    (ofReal_ne_zero.mpr hx)

theorem center_nonzero_from_graph (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x) : centerXi 0 ≠ 0 := by
  have ht0 : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ofReal_ne_zero.mpr (show 0 < ε from hε).ne'
  have hl := (analytic_log_residue (centerXi_analytic 0 (mem_univ _))
    (xi_finite_order 0)).comp ht0
  have hw : Tendsto (fun ε : ℝ => (ε:ℂ)) (𝓝[>] 0) (𝓝 0) :=
    ht0.mono_right nhdsWithin_le_nhds
  have hv := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl' : Tendsto (fun ε : ℝ => (ε:ℂ) * ((ε:ℂ) * ⟪v ε,v ε⟫_ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hw.mul (hw.mul (hv.inner (𝕜 := ℂ) hv))
  have he : (analyticOrderNatAt centerXi 0 : ℂ) = 0 := by
    apply tendsto_nhds_unique hl
    apply hl'.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    dsimp only [Function.comp_apply]
    have hp : 0 < (ε : ℂ).re := hε
    rw [sub_zero, xi_log_readout h ht hc hz hr hp, graphCoeff_real h ht hc hz h.zero_value]
    have hh := h ε ε
    rw [← two_mul, ← two_mul, mul_assoc] at hh
    rw [mul_left_cancel₀ two_ne_zero hh]
  have hord : analyticOrderAt centerXi 0 = 0 := by
    rw [← Nat.cast_analyticOrderNatAt (xi_finite_order _), Nat.cast_eq_zero]
    exact Nat.cast_eq_zero.mp he
  exact (centerXi_analytic 0 (mem_univ _)).analyticOrderAt_eq_zero.mp hord

/-- Full point-spectrum equivalence, including the central height. -/
theorem graph_eigen_iff_xi_all (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (t : ℝ) :
    (∃ w : E, w ≠ 0 ∧ (w,(t:ℂ) • w) ∈ (G v).toLinearPMap.graph) ↔
      centerXi (t * I) = 0 := by
  by_cases hn : t = 0
  · subst t
    rw [graph_exact h ht hz, ofReal_zero, zero_mul]
    simp only [zero_smul, iff_false_intro (center_nonzero_from_graph h ht hc hz hr)]
    exact iff_false_intro (fun ⟨w,hw,hg⟩ => hw (graph_zero_not_eigen h ht hc hg))
  exact graph_eigen_iff_xi h ht hc hz hr hn

theorem projection_mass (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {t : ℝ} (hnt : t ≠ 0) :
    ‖(poleSpace v t).starProjection (v 0)‖^2 =
      (analyticOrderNatAt centerXi (t * I) : ℝ) / t^2 :=
  (readoutMass_projection h ht hc t).symm.trans (readoutMass_eq h ht hc hz hr hnt)

#print axioms HPGen.projection_mass
#print axioms HPGen.abel_strong
#print axioms HPGen.readoutMass_projection
#print axioms HPGen.pole_proportional
#print axioms HPGen.graph_eigen_iff_xi_all
end HPGen
