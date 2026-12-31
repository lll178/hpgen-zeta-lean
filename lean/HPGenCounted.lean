import HPGenParseval
/- The abstract diagonal and truncation lemmas below are adapted from
the local project's Compact.lean and Main.lean. No zero-based model is imported.
The frequencies here are the support and layers of the graph boundary readout. -/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Tactic.NormNum

/-! Compact diagonal multipliers on complex ℓ² over arbitrary index types. -/
noncomputable section
open scoped Classical
open Set
namespace HPGen.Counted

abbrev LTwo (ι : Type*) := lp (fun _ : ι => ℂ) 2

variable {ι : Type*}

/-- A bounded symbol acts by multiplication on its entire Hilbert space. -/
def multiplier (b : ι → ℂ) (hb : ∃ C : ℝ, ∀ i, ‖b i‖ ≤ C) :
    LTwo ι →L[ℂ] LTwo ι :=
  let C := (hb.choose : ℂ)
  let v (x : LTwo ι) := C • x
  have hm (x : LTwo ι) (i : ι) : ‖b i * x i‖ ≤ ‖v x i‖ := by
    change ‖b i * x i‖ ≤ ‖C * x i‖
    rw [norm_mul, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact le_trans (hb.choose_spec i) (by simpa [C] using le_abs_self hb.choose)
  let T : LTwo ι →ₗ[ℂ] LTwo ι :=
    { toFun := fun x => ⟨fun i => b i * x i, (lp.memℓp (v x)).mono' (hm x)⟩
      map_add' := fun x y => lp.ext <| funext fun i => mul_add (b i) (x i) (y i)
      map_smul' := fun c x => lp.ext <| funext fun i => mul_left_comm (b i) c (x i) }
  T.mkContinuous ‖C‖ fun x => by
    rw [← norm_smul]
    exact lp.norm_mono (by norm_num) (hm x)

theorem multiplier_apply (b : ι → ℂ) (hb : ∃ C : ℝ, ∀ i, ‖b i‖ ≤ C)
    (x : LTwo ι) (i : ι) : multiplier b hb x i = b i * x i := rfl

private def coord (i : ι) : LTwo ι →L[ℂ] ℂ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (lp.lipschitzWith_one_eval 2 i).continuous

private def piece (b : ι → ℂ) (i : ι) : LTwo ι →L[ℂ] LTwo ι :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i).comp (b i • coord i)

private theorem piece_apply (b : ι → ℂ) (i : ι) (x : LTwo ι) :
    piece b i x = (lp.single 2 i (b i * x i) : LTwo ι) := rfl

/-- The truncation supported on a finite set is a sum of compact rank-at-most-one
operators, independently of possible repetitions among the values of the symbol. -/
private theorem trunc_compact (b : ι → ℂ) (s : Finset ι) :
    IsCompactOperator ((∑ i ∈ s, piece b i) : LTwo ι →L[ℂ] LTwo ι) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h : IsCompactOperator (piece b i) :=
      (isCompactOperator_of_locallyCompactSpace_dom (b i • coord i)).clm_comp
        (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i)
    exact h.add ih

private theorem trunc_apply (b : ι → ℂ) (s : Finset ι) (x : LTwo ι) (j : ι) :
    (∑ i ∈ s, piece b i) x j = if j ∈ s then b j * x j else 0 := by
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  have h (i : ι) : piece b i x j = if j = i then b j * x j else 0 := by
    rw [piece_apply]
    by_cases hji : j = i
    · subst j; rw [lp.single_apply_self, ite_eq_left rfl]
    · rw [lp.single_apply_ne _ _ _ hji, ite_eq_right hji]
  simp_rw [h]
  simp

/-- Compactness follows from a uniform operator-norm estimate for the discarded
tail. No enumeration of the indices or summability of the symbol is needed. -/
theorem compact_multiplier (b : ι → ℂ) (hb : ∃ C : ℝ, ∀ i, ‖b i‖ ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖b i‖}.Finite) :
    IsCompactOperator (multiplier b hb) := by
  have hclosed : IsClosed {T : LTwo ι →L[ℂ] LTwo ι | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  change multiplier b hb ∈ {T : LTwo ι →L[ℂ] LTwo ι | IsCompactOperator T}
  rw [← hclosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let s := (h (ε/2) (half_pos hε)).toFinset
  refine ⟨∑ i ∈ s, piece b i, trunc_compact b s, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _
    (half_pos hε).le ?_) (half_lt_self hε)
  intro x
  have he : ‖((ε/2 : ℝ) : ℂ) • x‖ = ε/2 * ‖x‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
  rw [← he]
  apply lp.norm_mono (by norm_num)
  intro j
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, multiplier_apply,
    trunc_apply, lp.coeFn_smul, Pi.smul_apply]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [ite_eq_right hj, sub_zero, norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    have hj' : ¬ ε/2 ≤ ‖b j‖ := by simpa [s] using hj
    exact mul_le_mul_of_nonneg_right (lt_of_not_ge hj').le (norm_nonneg _)

end HPGen.Counted

open scoped InnerProductSpace ComplexConjugate
namespace HPGen.Counted

abbrev Hilb (ι : Type*) := lp (fun _ : ι => ℂ) 2

section Diag
variable {ι : Type*} (a : ι → ℝ)

/-- Maximal domain of a real diagonal multiplier in complex Hilbert space. -/
def dom : Submodule ℂ (Hilb ι) where
  carrier := {x | Memℓp (fun i => (a i : ℂ) * x i) 2}
  zero_mem' := by
    change Memℓp (fun i => (a i : ℂ) * 0) 2
    simp only [mul_zero]
    exact lp.memℓp (0 : Hilb ι)
  add_mem' := by
    intro x y hx hy
    change Memℓp (fun i => (a i : ℂ) * x i) 2 at hx
    change Memℓp (fun i => (a i : ℂ) * y i) 2 at hy
    change Memℓp (fun i => (a i : ℂ) * (x i + y i)) 2
    simp only [mul_add]
    exact hx.add hy
  smul_mem' := by
    intro c x hx
    change Memℓp (fun i => (a i : ℂ) * x i) 2 at hx
    change Memℓp (fun i => (a i : ℂ) * (c * x i)) 2
    simp only [mul_left_comm (a _ : ℂ) c]
    exact hx.const_smul c

def diagOp : Hilb ι →ₗ.[ℂ] Hilb ι where
  domain := dom a
  toFun :=
    { toFun := fun x => ⟨fun i => (a i : ℂ) * x.val i, x.property⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        exact mul_add (a i : ℂ) (x.val i) (y.val i)
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        exact mul_left_comm (a i : ℂ) c (x.val i) }

theorem diag_apply (x : (diagOp a).domain) (i : ι) :
    diagOp a x i = (a i : ℂ) * x.val i := rfl

theorem single_mem (i : ι) (w : ℂ) :
    (lp.single 2 i w : Hilb ι) ∈ (diagOp a).domain := by
  change Memℓp (fun j => (a j : ℂ) * (lp.single 2 i w : Hilb ι) j) 2
  have hh : (fun j => (a j : ℂ) * (lp.single 2 i w : Hilb ι) j) =
      ⇑(lp.single 2 i ((a i : ℂ) * w) : Hilb ι) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  rw [hh]
  exact lp.memℓp _

theorem dense_dom : Dense ((diagOp a).domain : Set (Hilb ι)) := by
  intro x
  apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by simp) x)
  exact Filter.Eventually.of_forall fun s => subset_closure
    ((diagOp a).domain.sum_mem fun i _ => single_mem a i (x i))

theorem formal : (diagOp a).IsFormalAdjoint (diagOp a) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [diag_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem selfAdjoint : IsSelfAdjoint (diagOp a) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ ((formal a).le_adjoint (dense_dom a))
  have h (y : (diagOp a).adjoint.domain) (i : ι) :
      (diagOp a).adjoint y i = (a i : ℂ) * y.val i := by
    have hh := ((diagOp a).adjoint_isFormalAdjoint (dense_dom a)).symm
      ⟨_, single_mem a i 1⟩ y
    have he : diagOp a ⟨_, single_mem a i 1⟩ =
        (lp.single 2 i (a i : ℂ) : Hilb ι) := by
      apply lp.ext
      funext j
      rw [diag_apply]
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    rw [he] at hh
    change ⟪(lp.single 2 i (a i : ℂ) : Hilb ι), y.val⟫_ℂ =
      ⟪(lp.single 2 i 1 : Hilb ι), (diagOp a).adjoint y⟫_ℂ at hh
    simpa [lp.inner_single_left, RCLike.inner_apply, mul_comm] using hh.symm
  constructor
  · intro y hy
    change Memℓp (fun i => (a i : ℂ) * y i) 2
    rw [show (fun i => (a i : ℂ) * y i) = ⇑((diagOp a).adjoint ⟨y,hy⟩) from
      funext fun i => (h ⟨y,hy⟩ i).symm]
    exact lp.memℓp _
  · intro x y hxy
    apply lp.ext
    funext i
    rw [h, diag_apply, hxy]

end Diag

open HPGen.Layers Filter Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {v : ℝ → E} {m : ℝ → ℂ}

def freq (p : PosTime) := p.val

abbrev Index (v : ℝ → E) := Slots freq (wt v)

def height (v : ℝ → E) (p : Index v) : ℝ :=
  if p.2.2 then p.1.val else -p.1.val

def B (v : ℝ → E) := diagOp (height v)

theorem B_selfAdjoint (v : ℝ → E) : IsSelfAdjoint (B v) := selfAdjoint _

theorem inv_height (p : Index v) :
    invFreq freq (wt v) p = (height v p : ℂ)⁻¹ := by
  unfold invFreq height freq
  split <;> simp

theorem height_ne (p : Index v) : height v p ≠ 0 := by
  unfold height
  split
  · exact p.1.property.ne'
  · exact neg_ne_zero.mpr p.1.property.ne'

variable [CompleteSpace E]

theorem hs (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x) :
    HasSum (fun p : Index v => ‖invFreq freq (wt v) p‖^2) (2 * ∑' p, wt v p) :=
  hs_mass (n := fun p : PosTime => analyticOrderNatAt centerXi (p.val * Complex.I))
    (fun p => p.property) (fun p => readoutMass_eq h ht hc hz hr p.property.ne')
    (mass_bound h ht hc hz hr).1

theorem finite_tail {α : Type} {b : α → ℂ} (hs : Summable (fun i => ‖b i‖^2))
    (ε : ℝ) (hε : 0 < ε) : {i | ε ≤ ‖b i‖}.Finite := by
  have hh : ∀ᶠ i in cofinite, ‖b i‖^2 < ε^2 :=
    hs.tendsto_cofinite_zero.eventually (gt_mem_nhds (by positivity))
  apply (show {i | ¬ ‖b i‖^2 < ε^2}.Finite from hh).subset
  intro i hi
  exact not_lt.mpr (pow_le_pow_left₀ hε.le hi 2)

theorem actual_inverse (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x) :
    ∃ K : Hilb (Index v) →L[ℂ] Hilb (Index v),
      IsCompactOperator K ∧ IsSelfAdjoint K ∧
      (∀ x i, K x i = invFreq freq (wt v) i * x i) ∧
      (∀ x, ∃ y : (B v).domain, y.val = K x ∧ B v y = x) ∧
      (∀ y : (B v).domain, K (B v y) = y.val) := by
  let b := invFreq freq (wt v)
  have ht' : ∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖b i‖}.Finite :=
    finite_tail (hs h ht hc hz hr).summable
  have hb : ∃ C : ℝ, ∀ i, ‖b i‖ ≤ C := by
    obtain ⟨c,hc'⟩ := ((ht' 1 zero_lt_one).image (fun i => ‖b i‖)).bddAbove
    refine ⟨max 1 c,fun i => ?_⟩
    by_cases hi : 1 ≤ ‖b i‖
    · exact le_max_of_le_right (hc' ⟨i,hi,rfl⟩)
    exact le_max_of_le_left (le_of_not_ge hi)
  let K := multiplier b hb
  have act (x : Hilb (Index v)) (i : Index v) : K x i = (height v i : ℂ)⁻¹ * x i := by
    rw [← inv_height]; rfl
  refine ⟨K,compact_multiplier b hb ht',?_,fun _ _ => rfl,?_,?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    change ⟪K x i, y i⟫_ℂ = ⟪x i, K y i⟫_ℂ
    rw [act,act]
    simp only [RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
    ring
  · intro x
    have he : (fun i => (height v i : ℂ) * K x i) = ⇑x := by
      funext i
      rw [act,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (height_ne i))]
    have hx : K x ∈ (B v).domain := by
      change Memℓp (fun i => (height v i : ℂ) * K x i) 2
      rw [he]
      exact lp.memℓp _
    exact ⟨⟨_,hx⟩,rfl,lp.ext he⟩
  · intro y
    apply lp.ext
    funext i
    rw [act]
    change (height v i : ℂ)⁻¹ * ((height v i : ℂ) * y.val i) = y.val i
    rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (height_ne i))]

#print axioms B_selfAdjoint
#print axioms actual_inverse
end HPGen.Counted
