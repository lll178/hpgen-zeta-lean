import HPGenConserve
import HPGenResult

/-! The regularized product evaluated on the compact inverse itself.
The formula below is specific to the given diagonal realization. -/
noncomputable section
open Complex Filter Topology
open scoped Classical
namespace HPGen.Counted
open HPGen.Layers
variable {ι : Type}

def entry (K : Hilb ι →L[ℂ] Hilb ι) (i : ι) : ℂ := K (lp.single 2 i 1) i

def diagonalDet (K : Hilb ι →L[ℂ] Hilb ι) (z : ℂ) : ℂ :=
  ∏' i, reg (z * entry K i)

theorem entry_eq {K : Hilb ι →L[ℂ] Hilb ι} {b : ι → ℂ}
    (ha : ∀ x i, K x i = b i * x i) : entry K = b := by
  funext i
  rw [entry,ha,lp.single_apply_self,mul_one]

theorem scales {K : Hilb ι →L[ℂ] Hilb ι}
    (hs : Summable (fun i => ‖entry K i‖^2)) (z : ℂ) :
    Summable (fun i => ‖z * entry K i‖^2) := by
  simpa only [norm_mul,mul_pow] using hs.mul_left (‖z‖^2)

theorem regular_test {K : Hilb ι →L[ℂ] Hilb ι}
    (hs : Summable (fun i => ‖entry K i‖^2)) (z : ℂ) :
    diagonalDet K z = 0 ↔ ∃ i, z * entry K i = 1 := by
  constructor
  · intro hd
    by_contra! hn
    have hu := scales hs z
    have h : Summable (fun i => ‖reg (z * entry K i) - 1‖) := by
      apply (hu.mul_left 3).of_norm_bounded_eventually
      filter_upwards [hu.tendsto_cofinite_zero.eventually_le_const zero_lt_one] with i hi
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact reg_bound (by nlinarith [norm_nonneg (z * entry K i)])
    have hp : ∀ i, 1 + (reg (z * entry K i) - 1) ≠ 0 := by
      intro i
      rw [add_sub_cancel,reg]
      exact mul_ne_zero (sub_ne_zero.mpr (hn i).symm) (Complex.exp_ne_zero _)
    have he := tprod_one_add_ne_zero_of_summable hp h
    exact he (by simpa only [diagonalDet,add_sub_cancel] using hd)
  · rintro ⟨i,hi⟩
    exact tprod_of_exists_eq_zero ⟨i,by simp [reg,hi]⟩

theorem pencil_test {K : Hilb ι →L[ℂ] Hilb ι}
    (ha : ∀ (x : Hilb ι) i, K x i = entry K i * x i)
    (hs : Summable (fun i => ‖entry K i‖^2)) (z : ℂ) :
    diagonalDet K z = 0 ↔ ∃ x : Hilb ι, x ≠ 0 ∧ z • K x = x := by
  rw [regular_test hs]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨lp.single 2 i 1,?_,?_⟩
    · intro he
      have he' := congrArg (fun v : Hilb ι => v i) he
      simp only [lp.single_apply_self,lp.coeFn_zero,Pi.zero_apply] at he'
      exact one_ne_zero he'
    · apply lp.ext
      funext j
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ha, ← mul_assoc]
      by_cases he : j = i
      · rw [he,hi,one_mul]
      · rw [lp.single_apply_ne _ _ _ he,mul_zero]
  · rintro ⟨x,hx,he⟩
    by_contra! hn
    apply hx
    apply lp.ext
    funext i
    have hi := congrArg (fun v : Hilb ι => v i) he
    change z * K x i = x i at hi
    rw [ha, ← mul_assoc] at hi
    exact (mul_eq_zero.mp (show (z * entry K i - 1) * x i = 0 by
      rw [sub_mul,hi,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr (hn i))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def ExactInverse (v : ℝ → E) : Prop :=
  ∃ K : Hilb (Index v) →L[ℂ] Hilb (Index v),
    IsCompactOperator K ∧ IsSelfAdjoint K ∧
    (∀ x i, K x i = entry K i * x i) ∧
    (∀ x, ∃ y : (B v).domain, y.val = K x ∧ B v y = x) ∧
    (∀ y : (B v).domain, K (B v y) = y.val) ∧
    HasSum (fun i => ‖entry K i‖^2) (‖v 0‖^2) ∧
    ∀ z : ℂ, HasProd (fun i => reg (z * entry K i)) (centerXi (I*z) / centerXi 0) ∧
      diagonalDet K z = centerXi (I*z) / centerXi 0 ∧
      (centerXi (I*z) = 0 ↔ ∃ x : Hilb (Index v), x ≠ 0 ∧ z • K x = x)

theorem exactInverse {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ} [Fact (liftL L).PosSemidef]
    (a : Axis m L) : ExactInverse (vec L) := by
  obtain ⟨_,_,_,hs,K,hk,hadj,hact,hl,hr⟩ := realize a
  have hentry : entry K = invFreq freq (wt (vec L)) := entry_eq hact
  rw [← hentry, a.total_mass.tsum_eq, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hs
  rw [← hentry] at hact
  refine ⟨K,hk,hadj,hact,hl,hr,hs,fun z => ?_⟩
  have he : diagonalDet K z = centerXi (I*z) / centerXi 0 := by
    rw [diagonalDet,hentry]
    exact a.det₂_full z
  have h0 := Complex.ofReal_ne_zero.mpr (a.pos 0).ne'
  rw [centerXiReal_cast,ofReal_zero] at h0
  rw [← he, ← pencil_test hact hs.summable]
  refine ⟨(reg_product (scales hs.summable z)).hasProd,rfl,?_⟩
  rw [he,div_eq_zero_iff, or_iff_left h0]

#print axioms pencil_test
#print axioms exactInverse
end HPGen.Counted

