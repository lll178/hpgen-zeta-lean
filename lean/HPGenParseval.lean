import HPGenOrder
import HPGenReadDet

/-! Completeness of the scalar mass budget forces the entire paired expansion.
The partial sums are taken over the positive real axis with both signs retained.
No enumeration of zeros or choice of normalized eigenvectors is used. -/
noncomputable section
open Complex Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace HPGen
open Layers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : ℝ → E} {m : ℝ → ℂ}

def atomVec (v : ℝ → E) (t : ℝ) : E :=
  (poleSpace v t).starProjection (v 0)

def pairVec (v : ℝ → E) (p : PosTime) : E :=
  atomVec v p.val + atomVec v (-p.val)

theorem mass_even (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {t : ℝ} (ht0 : t ≠ 0) : readoutMass v (-t) = readoutMass v t := by
  have he : analyticOrderAt centerXi (-((t:ℂ) * I)) =
      analyticOrderAt centerXi ((t:ℂ) * I) := by
    let g : ℂ → ℂ := fun z => -z
    have hg : AnalyticAt ℂ g ((t:ℂ) * I) := by unfold g; fun_prop
    have hd : deriv g ((t:ℂ) * I) ≠ 0 := by simp [g]
    have ha : centerXi ∘ g = centerXi := funext centerXi_even
    exact (analyticOrderAt_comp_of_deriv_ne_zero (f := centerXi) hg hd).symm.trans
      (by rw [ha])
  rw [readoutMass_eq h ht hc hz hr (neg_ne_zero.mpr ht0), readoutMass_eq h ht hc hz hr ht0,
    ofReal_neg, neg_mul, neg_sq]
  simp only [analyticOrderNatAt, he]

theorem atomVec_graph (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) : (atomVec v t,(t:ℂ) • atomVec v t) ∈ G v :=
  (mem_poleSpace h ht hc t _).mp ((poleSpace v t).starProjection_apply_mem _)

theorem atomVec_orthogonal (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {s t : ℝ} (hst : s ≠ t) : ⟪atomVec v s,atomVec v t⟫_ℂ = 0 := by
  have hi := symGraph h (atomVec_graph h ht hc s) (atomVec_graph h ht hc t)
  simp only [inner_smul_left, inner_smul_right, conj_ofReal] at hi
  exact (mul_eq_zero.mp (show ((s:ℂ) - t) * ⟪atomVec v s,atomVec v t⟫_ℂ = 0 by
    rw [sub_mul, hi, sub_self])).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hst))

theorem atomVec_inner (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (t : ℝ) : ⟪atomVec v t, v 0⟫_ℂ = (readoutMass v t : ℂ) := by
  rw [readoutMass_projection h ht hc, ofReal_pow]
  have he : ⟪v 0 - atomVec v t,atomVec v t⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ ((poleSpace v t).starProjection_apply_mem _)
  rw [inner_sub_left, atomVec] at he
  rw [atomVec, Submodule.inner_starProjection_left_eq_right, sub_eq_zero.mp he,
    inner_self_eq_norm_sq_to_K]
  rfl

theorem pairVec_orthogonal (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {p q : PosTime} (hne : p ≠ q) : ⟪pairVec v p,pairVec v q⟫_ℂ = 0 := by
  have h0 : p.val ≠ q.val := fun he => hne (Subtype.ext he)
  have hp := p.property
  have hq := q.property
  simp only [pairVec, inner_add_left, inner_add_right,
    atomVec_orthogonal h ht hc h0,
    atomVec_orthogonal h ht hc (show p.val ≠ -q.val by linarith),
    atomVec_orthogonal h ht hc (show -p.val ≠ q.val by linarith),
    atomVec_orthogonal h ht hc (show -p.val ≠ -q.val from fun he => h0 (neg_injective he)), add_zero]

theorem pairVec_inner (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x) (p : PosTime) :
    ⟪pairVec v p,v 0⟫_ℂ = ((2 * wt v p : ℝ) : ℂ) := by
  rw [pairVec, inner_add_left, atomVec_inner h ht hc, atomVec_inner h ht hc,
      mass_even h ht hc hz hr p.property.ne', two_mul, ofReal_add]
  rfl

theorem pairVec_self (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (p : PosTime) : ⟪pairVec v p,pairVec v p⟫_ℂ = ⟪pairVec v p,v 0⟫_ℂ := by
  have hp := p.property
  have he (t : ℝ) : ⟪atomVec v t,atomVec v t⟫_ℂ = ⟪atomVec v t,v 0⟫_ℂ := by
    have hi : ⟪v 0 - atomVec v t,atomVec v t⟫_ℂ = 0 :=
      Submodule.starProjection_inner_eq_zero _ _ ((poleSpace v t).starProjection_apply_mem _)
    rw [inner_sub_left] at hi
    exact (sub_eq_zero.mp hi).symm.trans (Submodule.inner_starProjection_left_eq_right
      (poleSpace v t) (v 0) (v 0)).symm
  simp only [pairVec, inner_add_left, inner_add_right, he,
    atomVec_orthogonal h ht hc (show p.val ≠ -p.val by linarith),
    atomVec_orthogonal h ht hc (show -p.val ≠ p.val by linarith), add_zero, zero_add]


theorem pair_parseval_error (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x) (s : Finset PosTime) :
    ‖(∑ p ∈ s, pairVec v p) - v 0‖ ^ 2 =
      ‖v 0‖ ^ 2 - ∑ p ∈ s, 2 * wt v p := by
  classical
  let y := ∑ p ∈ s, pairVec v p
  have ha : ⟪y,y⟫_ℂ = ⟪y,v 0⟫_ℂ := by
    unfold y
    rw [sum_inner, sum_inner]
    apply Finset.sum_congr rfl
    intro p hp
    rw [inner_sum, Finset.sum_eq_single_of_mem p hp
      (fun q _ hq => pairVec_orthogonal h ht hc hq.symm), pairVec_self h ht hc p]
  have hb : ⟪v 0,y⟫_ℂ = ((∑ p ∈ s, 2 * wt v p : ℝ) : ℂ) := by
    rw [← inner_conj_symm]
    simp only [y, sum_inner, pairVec_inner h ht hc hz hr, map_sum, conj_ofReal, ofReal_sum]
  apply ofReal_injective
  rw [ofReal_pow, ofReal_sub, ofReal_pow]
  change (↑‖y - v 0‖ : ℂ)^2 = (↑‖v 0‖ : ℂ)^2 - _
  have norm_inner (w : E) : (↑‖w‖ : ℂ)^2 = ⟪w,w⟫_ℂ := (inner_self_eq_norm_sq_to_K w).symm
  rw [norm_inner, norm_inner, inner_sub_left, inner_sub_right, inner_sub_right, ha, hb]
  ring

theorem sum_pairVec (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (hs : HasSum (wt v) (‖v 0‖^2 / 2)) :
    HasSum (pairVec v) (v 0) := by
  have hh : Tendsto (fun s : Finset PosTime => ∑ p ∈ s, 2 * wt v p)
      atTop (𝓝 (‖v 0‖^2)) := by
    have hm : HasSum (fun p => 2 * wt v p) (2 * (‖v 0‖^2 / 2)) := hs.mul_left 2
    rw [show 2 * (‖v 0‖^2 / 2) = ‖v 0‖^2 by ring] at hm
    exact hm
  have he := ((tendsto_const_nhds (x := ‖v 0‖^2)).sub hh).sqrt
  rw [sub_self, Real.sqrt_zero] at he
  change Tendsto (fun s : Finset PosTime => ∑ p ∈ s, pairVec v p) atTop (𝓝 (v 0))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply he.congr'
  exact Eventually.of_forall fun s => by
    dsimp only
    rw [← pair_parseval_error h ht hc hz hr, Real.sqrt_sq (norm_nonneg _)]

theorem atomVec_solve (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ⟪atomVec v t,firstCoord v (solveGraph v x (v 0))⟫_ℂ =
      (readoutMass v t : ℂ) * ((x:ℂ) - I*t)⁻¹ := by
  let p := solveGraph v x (v 0)
  have hv : pencil v x p = v 0 := solveGraph_spec h ht hc (z := x) hx.ne' _
  have he := congrArg (fun w => ⟪atomVec v t,w⟫_ℂ) hv
  have hi := symGraph h (atomVec_graph h ht hc t) p.property
  simp only [inner_smul_left, conj_ofReal] at hi
  rw [pencil_apply, inner_sub_right, inner_smul_right, inner_smul_right, ← hi,
    atomVec_inner h ht hc] at he
  have hn : (x:ℂ) - I * t ≠ 0 := by
    intro e
    have hreal := congrArg Complex.re e
    simp at hreal
    exact hx.ne' hreal
  change ⟪atomVec v t,p.val.1⟫_ℂ = _
  rw [← div_eq_mul_inv, eq_div_iff hn]
  linear_combination he


theorem expand_of_total (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (hs : HasSum (wt v) (‖v 0‖^2 / 2)) : Atomic v := by
  refine ⟨hs,?_⟩
  intro x hx
  let u := firstCoord v (solveGraph v x (v 0))
  have hp (p : PosTime) : ⟪pairVec v p,u⟫_ℂ = pairEntry p.val (wt v p) x := by
    unfold u pairVec
    rw [inner_add_left, atomVec_solve h ht hc hx, atomVec_solve h ht hc hx,
      mass_even h ht hc hz hr p.property.ne', ofReal_neg, mul_neg, sub_neg_eq_add]
    unfold wt pairEntry
    rw [mul_add]
  have hsum : Tendsto (fun s : Finset PosTime => ∑ p ∈ s, pairVec v p)
      atTop (𝓝 (v 0)) := sum_pairVec h ht hc hz hr hs
  change Tendsto (fun s : Finset PosTime => ∑ p ∈ s, pairEntry p.val (wt v p) x)
    atTop (𝓝 ⟪v 0,u⟫_ℂ)
  apply (hsum.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))).congr'
  exact Eventually.of_forall fun s => by simp only [sum_inner, hp]

theorem graph_determinant_of_total (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (hs : HasSum (wt v) (‖v 0‖^2 / 2)) (z : ℂ) :
    graphDet v z = centerXi (I*z) / centerXi 0 :=
  graph_determinant h ht hc hz hr (center_nonzero_from_graph h ht hc hz hr)
    (expand_of_total h ht hc hz hr hs) z

theorem Axis.det₂_of_total {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ} [Fact (liftL L).PosSemidef]
    (a : Axis m L) (hs : HasSum (wt (vec L)) (‖vec L 0‖^2 / 2)) (z : ℂ) :
    graphDet (vec L) z = centerXi (I*z) / centerXi 0 :=
  graph_determinant_of_total (vec_fits a.law) vec_total (vec_cont a.cont) (vec_lim a.vanish)
    (centerXi_tail a.der) hs z

#print axioms HPGen.sum_pairVec
#print axioms HPGen.expand_of_total
#print axioms HPGen.graph_determinant_of_total
#print axioms HPGen.Axis.det₂_of_total


/-- The upper half of the scalar budget is automatic for the actual graph. -/
theorem mass_bound (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x) :
    Summable (wt v) ∧ (∑' p, wt v p) ≤ ‖v 0‖^2 / 2 := by
  have hp : 0 ≤ wt v := by
    intro p
    change 0 ≤ readoutMass v p.val
    rw [readoutMass_projection h ht hc]
    exact sq_nonneg _
  have hb (s : Finset PosTime) : ∑ p ∈ s, wt v p ≤ ‖v 0‖^2 / 2 := by
    have hu := sq_nonneg ‖(∑ p ∈ s, pairVec v p) - v 0‖
    rw [pair_parseval_error h ht hc hz hr, ← Finset.mul_sum] at hu
    linarith
  exact ⟨summable_of_sum_le hp hb, Real.tsum_le_of_sum_le hp hb⟩

theorem total_of_mass_lower (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (hl : ‖v 0‖^2 / 2 ≤ ∑' p, wt v p) : HasSum (wt v) (‖v 0‖^2 / 2) := by
  obtain ⟨hs,hu⟩ := mass_bound h ht hc hz hr
  exact (le_antisymm hu hl) ▸ hs.hasSum

theorem Axis.det₂_of_lower {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ} [Fact (liftL L).PosSemidef]
    (a : Axis m L) (hl : ‖vec L 0‖^2 / 2 ≤ ∑' p, wt (vec L) p) (z : ℂ) :
    graphDet (vec L) z = centerXi (I*z) / centerXi 0 :=
  a.det₂_of_total (total_of_mass_lower (vec_fits a.law) vec_total (vec_cont a.cont)
    (vec_lim a.vanish) (centerXi_tail a.der) hl) z

/-- Each closed-graph resolvent preserves the span of its eigenvectors. -/
theorem solve_atom (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    firstCoord v (solveGraph v x (atomVec v t)) =
    ((x:ℂ) - I*t)⁻¹ • atomVec v t := by
  let p : G v := ⟨_,atomVec_graph h ht hc t⟩
  have he : pencil v x p = ((x:ℂ) - I*t) • atomVec v t := by
    rw [pencil_apply, sub_smul]
    change (x:ℂ) • atomVec v t - I • ((t:ℂ) • atomVec v t) = _
    rw [smul_smul]
  have hn : (x:ℂ) - I * t ≠ 0 := by
    intro hq
    have hreal := congrArg Complex.re hq
    simp at hreal
    exact hx hreal
  have hz : solveGraph v x (atomVec v t) = ((x:ℂ) - I*t)⁻¹ • p := by
    apply (pencil_invertible h ht hc (z := x) hx).inverse_apply_eq.mpr
    rw [map_smul, he, inv_smul_smul₀ hn]
  rw [hz, map_smul]
  rfl

theorem solve_cyclic (h : Fits v m) (ht : Total v) (hc : Continuous v)
    {x : ℝ} (hx : x ≠ 0) :
    v x = v 0 - (x:ℂ) • firstCoord v (solveGraph v x (v 0)) := by
  let p : G v := ⟨edge v 0 x,edge_mem _ _ _⟩
  have he : pencil v x p = (x:ℂ) • v 0 := by
    change (x:ℂ) • (v 0 - v x) - I • ((-I) • (((0:ℝ):ℂ) • v 0 - (x:ℂ) • v x)) = _
    rw [ofReal_zero, zero_smul, zero_sub, neg_smul, smul_neg I ((x:ℂ) • v x), neg_neg,
      smul_smul I I, I_mul_I, neg_one_smul, smul_sub]
    abel
  have hz : (x:ℂ) • solveGraph v x (v 0) = p := by
    rw [← map_smul]
    exact (pencil_invertible h ht hc (z := x) hx).inverse_apply_eq.mpr he.symm
  rw [← map_smul, hz]
  change v x = v 0 - (v 0 - v x)
  abel

/-- Equality in the scalar budget forces the original eigenvectors to
span the full space. This excludes every residual continuous component. -/
theorem atomVec_total (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (hs : HasSum (wt v) (‖v 0‖^2 / 2)) :
    Dense (Submodule.span ℂ (Set.range (atomVec v)) : Set E) := by
  let S := Submodule.span ℂ (Set.range (atomVec v))
  let W := S.topologicalClosure
  have hcl : IsClosed (W : Set E) := S.isClosed_topologicalClosure
  have ha (t : ℝ) : atomVec v t ∈ W :=
    S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self _))
  have hv : Tendsto (fun s : Finset PosTime => ∑ p ∈ s, pairVec v p)
      atTop (𝓝 (v 0)) := sum_pairVec h ht hc hz hr hs
  have h0 : v 0 ∈ W := hcl.mem_of_tendsto hv (Eventually.of_forall fun s =>
    W.sum_mem (fun p _ => W.add_mem (ha p.val) (ha (-p.val))))
  have hinc : Submodule.span ℂ (Set.range v) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    by_cases hx : x = 0
    · exact hx ▸ h0
    rw [solve_cyclic h ht hc hx]
    apply W.sub_mem h0
    apply W.smul_mem
    let T := (firstCoord v).comp (solveGraph v x)
    have hm (s : Finset PosTime) : T (∑ p ∈ s, pairVec v p) ∈ W := by
      rw [map_sum]
      apply W.sum_mem
      intro p _
      rw [pairVec, map_add]
      have hT (t : ℝ) : T (atomVec v t) ∈ W := by
        change firstCoord v (solveGraph v x (atomVec v t)) ∈ W
        rw [solve_atom h ht hc hx]
        exact W.smul_mem _ (ha t)
      exact W.add_mem (hT _) (hT _)
    exact hcl.mem_of_tendsto ((T.continuous.tendsto _).comp hv) (Eventually.of_forall hm)
  exact fun w => (Submodule.topologicalClosure_minimal _ hinc hcl) (ht w)

#print axioms HPGen.atomVec_total
#print axioms HPGen.Axis.det₂_of_lower
end HPGen
