import HPGenKernel
import Mathlib.Tactic.FieldSimp
noncomputable section
open Complex Filter Topology
namespace HPGen

def Table {ι : Type} [Fintype ι] (K : ι → ι → ℝ) : Prop :=
  ∀ c : ι → ℂ, 0 ≤ (∑ i, ∑ j, star (c i) * c j * (K i j : ℂ)).re

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem Table.pull {A : ι × κ → ι × κ → ℝ} {B : ι → ι → ℝ}
    (ha : Table A) (w : ι → κ → ℝ)
    (he : ∀ i j, B i j = ∑ a, ∑ b, w i a * w j b * A (i,a) (j,b)) :
    Table B := by
  intro c
  have h := ha (fun p => c p.1 * (w p.1 p.2 : ℂ))
  simp only [Fintype.sum_prod_type] at h
  refine le_trans h (le_of_eq (congrArg Complex.re ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [he, Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_mul,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem Table.limit {α : Type} {l : Filter α} [l.NeBot]
    {A : α → ι → ι → ℝ} {B : ι → ι → ℝ}
    (ha : ∀ᶠ r in l, Table (A r))
    (he : ∀ i j, Tendsto (fun r => A r i j) l (𝓝 (B i j))) : Table B := by
  intro c
  have ht : Tendsto (fun r => ∑ i, ∑ j, star (c i) * c j * (A r i j : ℂ))
      l (𝓝 (∑ i, ∑ j, star (c i) * c j * (B i j : ℂ))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (he i j)).const_mul _
  exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
    (ha.mono fun _ hp => hp c)

/-- Two-variable divided differences at zero. No sign condition on the jets. -/
structure Jets (P : ℝ → ℝ → ℝ) where
  K : ℕ → ℕ → ℝ → ℝ → ℝ
  base : K 0 0 = P
  cont : ∀ a b, Continuous (fun p : ℝ × ℝ => K a b p.1 p.2)
  left : ∀ a b x y, x * K (a+1) b x y = K a b x y - K a b 0 y
  right : ∀ a b x y, y * K a (b+1) x y = K a b x y - K a b x 0
  series : ∀ x y, Tendsto (fun N : ℕ =>
    ∑ i : Fin N, ∑ j : Fin N, x^i.val * y^j.val * K i.val j.val 0 0) atTop (𝓝 (P x y))

namespace Jets
variable {P : ℝ → ℝ → ℝ} (J : Jets P)

def wt (k : ℕ) (x : ℝ) : Bool → ℝ :=
  if k = 0 then fun b => if b then 1 else 0
  else fun b => if b then x⁻¹ else -x⁻¹

def pt (x : ℝ) (b : Bool) := if b then x else 0

theorem row (k b : ℕ) (x y : ℝ) (hx : 0 < x) :
    J.K k b x y = ∑ t : Bool, wt k x t * J.K (k-1) b (pt x t) y := by
  cases k with
  | zero => simp [wt,pt]
  | succ k =>
    simp only [wt,pt,Fintype.sum_bool, Nat.succ_ne_zero, ↓reduceIte,Bool.false_eq_true,
      Nat.succ_sub_one, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    rw [← J.left, inv_mul_cancel_left₀ hx.ne']

theorem col (a k : ℕ) (x y : ℝ) (hy : 0 < y) :
    J.K a k x y = ∑ t : Bool, wt k y t * J.K a (k-1) x (pt y t) := by
  cases k with
  | zero => simp [wt,pt]
  | succ k =>
    simp only [wt,pt,Fintype.sum_bool, Nat.succ_ne_zero, ↓reduceIte,Bool.false_eq_true,
      Nat.succ_sub_one, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    rw [← J.right, inv_mul_cancel_left₀ hy.ne']

def Good (n : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (k : ι → ℕ), (∀ i, k i ≤ n) →
    ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → Table (fun i j => J.K (k i) (k j) (x i) (x j))

theorem extend (n : ℕ) (h : ∀ {ι : Type} [Fintype ι] (k : ι → ℕ), (∀ i, k i ≤ n) →
    ∀ x : ι → ℝ, (∀ i, 0 < x i) → Table (fun i j => J.K (k i) (k j) (x i) (x j))) :
    J.Good n := by
  intro ι _ k hk x hx
  refine Table.limit (l := 𝓝[>] (0:ℝ))
    (A := fun r i j => J.K (k i) (k j) (x i + r) (x j + r)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact h k hk _ fun i => add_pos_of_nonneg_of_pos (hx i) hr
  intro i j
  have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [add_zero, Function.comp_def] using
    ((J.cont (k i) (k j)).tendsto _).comp (((tendsto_const_nhds (x := x i)).add h0).prodMk_nhds
      ((tendsto_const_nhds (x := x j)).add h0))

theorem step (n : ℕ) (h : J.Good n) : J.Good (n+1) := by
  apply J.extend
  intro ι _ k hk x hx
  have hh := h (fun p : ι × Bool => k p.1 - 1)
    (fun p => Nat.sub_le_iff_le_add.mpr (hk p.1))
    (fun p => pt (x p.1) p.2) (by intro p; unfold pt; split; exact (hx _).le; exact le_rfl)
  apply hh.pull (fun i => wt (k i) (x i))
  intro i j
  rw [J.row _ _ _ _ (hx i)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [J.col _ _ _ _ (hx j), Finset.mul_sum]
  simp only [mul_assoc]

include J in
theorem global (h : ∀ {ι : Type} [Fintype ι] (x : ι → ℝ),
    (∀ i, 0 < x i) → Table (fun i j => P (x i) (x j))) : Joint P := by
  have good : ∀ n, J.Good n := by
    intro n
    induction n with
    | zero =>
      apply J.extend
      intro ι _ k hk x hx
      have hz (i : ι) : k i = 0 := Nat.eq_zero_of_le_zero (hk i)
      simp only [hz, J.base]
      exact h x hx
    | succ n ih => exact J.step n ih
  intro n x
  change Table (fun i j => P (x i) (x j))
  refine Table.limit (l := atTop)
    (A := fun (N : ℕ) i j => ∑ a : Fin N, ∑ b : Fin N,
      (x i)^a.val * (x j)^b.val * J.K a.val b.val 0 0)
    (Eventually.of_forall fun N => ?_) (fun i j => J.series _ _)
  have hN := good N (fun p : Fin n × Fin N => p.2.val) (fun p => p.2.isLt.le)
    (fun _ => 0) (fun _ => le_rfl)
  exact hN.pull (fun i a => (x i)^a.val) (fun _ _ => rfl)

end Jets

theorem Table.sandwich {A : ι → ι → ℝ} (h : Table A) (d : ι → ℝ) :
    Table (fun i j => d i * d j * A i j) := by
  intro c
  have hh := h (fun i => c i * (d i : ℂ))
  refine le_trans hh (le_of_eq (congrArg Complex.re ?_))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def, map_mul, conj_ofReal, Complex.ofReal_mul]
  ring

/-- Transfer through the entire numerator, never dividing by x+y on the reflection diagonal. -/
theorem joint_of_positive {L : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hf : ∀ x, F x ≠ 0) (J : Jets (fun x y => F x * F y * L x y))
    (h : ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, 0 < x i) →
      Table (fun i j => L (x i) (x j))) : Joint L := by
  have hP := J.global (by
    intro ι _ x hx
    let e := (Fintype.equivFin ι).symm
    have ht : Table (fun i j => L (x i) (x j)) := by
      intro c
      have hh := h _ (fun i => x (e i)) (fun i => hx _) (fun i => c (e i))
      refine le_trans hh (le_of_eq (congrArg Complex.re ?_))
      refine Fintype.sum_equiv e _ _ fun i => ?_
      exact Fintype.sum_equiv e _ _ fun j => rfl
    exact ht.sandwich (F ∘ x))
  intro n x
  have hh : Table (fun i j => F (x i) * F (x j) * L (x i) (x j)) := hP n x
  have he : (fun i j => (F (x i))⁻¹ * (F (x j))⁻¹ * (F (x i) * F (x j) * L (x i) (x j))) =
      (fun i j => L (x i) (x j)) := by
    funext i j
    field_simp [hf]
  have hp := hh.sandwich (fun i => (F (x i))⁻¹)
  rw [he] at hp
  exact hp

#print axioms joint_of_positive
end HPGen
