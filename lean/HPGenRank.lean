import HPGenCounted

/-! Dimension of the genuine maximal-domain eigenspace. The copied layers
are determined by the common boundary readout, including zero copies. -/
noncomputable section
open scoped Classical
open Complex Filter Topology
namespace HPGen.Counted
open Layers
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (v : ℝ → E)

def block (t : ℝ) : Submodule ℂ (Hilb (Index v)) where
  carrier := {x | ∀ i : Index v, height v i ≠ t → x i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro x y hx hy i hi
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    change c * x i = 0
    rw [hx i hi, mul_zero]

theorem eigen_iff (t : ℝ) (x : Hilb (Index v)) :
    x ∈ block v t ↔ ∃ h : x ∈ (B v).domain, B v ⟨x,h⟩ = (t:ℂ) • x := by
  constructor
  · intro hx
    have eq : (fun i => (height v i : ℂ) * x i) = ⇑((t : ℂ) • x) := by
      funext i
      change (height v i : ℂ) * x i = (t : ℂ) * x i
      by_cases h : height v i = t
      · rw [h]
      · rw [hx i h, mul_zero, mul_zero]
    have h : x ∈ (B v).domain := by
      change Memℓp (fun i => (height v i : ℂ) * x i) 2
      rw [eq]
      exact lp.memℓp _
    exact ⟨h, lp.ext eq⟩
  · rintro ⟨h, he⟩ i hi
    have hi' : (height v i : ℂ) ≠ (t : ℂ) := fun e => hi (Complex.ofReal_injective e)
    have he' : (height v i : ℂ) * x i = (t : ℂ) * x i :=
      congrArg (fun z : Hilb (Index v) => z i) he
    exact (mul_eq_zero.mp ((sub_mul _ _ _).trans (sub_eq_zero.mpr he'))).resolve_left
      (sub_ne_zero.mpr hi')

def signed (p : PosTime) (s : Bool) := if s then p.val else -p.val
def evalBlock (p : PosTime) (s : Bool) :
    block v (signed p s) →ₗ[ℂ] (Fin (count p.val (wt v p)) → ℂ) where
  toFun x k := x.val ⟨p,k,s⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem signed_inj (p q : PosTime) (s b : Bool) (h : signed q b = signed p s) :
    q = p ∧ b = s := by
  have hp := p.property
  have hq := q.property
  cases b <;> cases s <;> simp [signed] at h ⊢
  · exact Subtype.ext h
  · linarith
  · linarith
  · exact Subtype.ext h

theorem eval_bij (p : PosTime) (s : Bool) : Function.Bijective (evalBlock v p s) := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply lp.ext
    funext i
    obtain ⟨q,k,b⟩ := i
    by_cases he : signed q b = signed p s
    · obtain ⟨rfl,rfl⟩ := signed_inj p q s b he
      exact congrFun h k
    · exact (x.property ⟨q,k,b⟩ he).trans (y.property ⟨q,k,b⟩ he).symm
  · intro f
    let u (k : Fin (count p.val (wt v p))) : Hilb (Index v) :=
      lp.single 2 ⟨p,k,s⟩ (f k)
    have hu (k : Fin (count p.val (wt v p))) : u k ∈ block v (signed p s) := by
      intro i hi
      exact lp.single_apply_ne _ _ _ (fun e => hi (congrArg (height v) e))
    refine ⟨⟨∑ k, u k, (block v (signed p s)).sum_mem fun k _ => hu k⟩, ?_⟩
    funext j
    change (∑ k, u k) ⟨p,j,s⟩ = f j
    rw [lp.coeFn_sum,Finset.sum_apply,Finset.sum_eq_single j]
    · exact lp.single_apply_self _ _ _
    · intro k _ h
      apply lp.single_apply_ne
      intro e
      exact h (Fin.ext (congrArg (fun p : Index v => p.2.1.val) e.symm))
    · simp

theorem rank_signed (p : PosTime) (s : Bool) :
    Module.finrank ℂ (block v (signed p s)) = count p.val (wt v p) := by
  rw [(LinearEquiv.ofBijective _ (eval_bij v p s)).finrank_eq,Module.finrank_pi,Fintype.card_fin]

variable {v} [CompleteSpace E] {m : ℝ → ℂ}

theorem actual_rank (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (t : ℝ) :
    Module.finrank ℂ (block v t) = analyticOrderNatAt riemannZeta (1/2 + t * I) := by
  rw [← line_order]
  rcases lt_trichotomy t 0 with hneg|rfl|hpos
  · let p : PosTime := ⟨-t,neg_pos.mpr hneg⟩
    have he : t = signed p false := by simp [signed,p]
    rw [he,rank_signed]
    have hm : wt v p = (analyticOrderNatAt centerXi ((signed p false : ℂ) * I) : ℝ) / p.val^2 := by
      change readoutMass v p.val = (analyticOrderNatAt centerXi ((↑(-p.val) : ℂ) * I) : ℝ) / p.val^2
      rw [← mass_even h ht hc hz hr p.property.ne',
        readoutMass_eq h ht hc hz hr (neg_ne_zero.mpr p.property.ne'), neg_sq]
    exact recover p.property hm
  · have hb : block v 0 = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      exact lp.ext (funext fun i => hx i (height_ne i))
    rw [hb, ofReal_zero,zero_mul]
    have hne := center_nonzero_from_graph h ht hc hz hr
    have h0 := (centerXi_analytic 0 (Set.mem_univ _)).analyticOrderAt_eq_zero.mpr hne
    simp [analyticOrderNatAt,h0]
  · let p : PosTime := ⟨t,hpos⟩
    exact (rank_signed v p true).trans (recovered_layers h ht hc hz hr p)

#print axioms eigen_iff
#print axioms actual_rank
end HPGen.Counted
