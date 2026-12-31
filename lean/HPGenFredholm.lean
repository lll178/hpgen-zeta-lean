import HPGenPencil
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! Resolve invertibility of the full complex pencil in the Banach algebra
of bounded operators. The compact Fredholm alternative applies to zK at 1,
including z = 0. -/
noncomputable section
open Complex
namespace HPGen

theorem pencil_fredholm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {K : E →L[ℂ] E} (hk : IsCompactOperator K) (z : ℂ) :
    (∃ x : E, x ≠ 0 ∧ z • K x = x) ↔ ¬ IsUnit (1 - z • K) := by
  have hc : IsCompactOperator (z • K : E →L[ℂ] E) := hk.smul z
  have he := hc.hasEigenvalue_iff_mem_spectrum (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [spectrum.mem_iff, map_one, Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at he
  rw [← he]
  simp only [Module.End.mem_eigenspace_iff,one_smul]
  exact exists_congr fun _ => and_comm

def NontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1

theorem full_zero (hoff : ∀ z : ℂ, z.re ≠ 0 → centerXi z ≠ 0) (s : ℂ) :
    centerXi (s - 1/2) = 0 ↔ NontrivialZero s := by
  constructor
  · intro hf
    have he : s.re = 1/2 := by
      by_contra h
      exact hoff _ (by simpa [sub_eq_zero] using h : (s-1/2).re ≠ 0) hf
    have h0 : s ≠ 0 := by intro h; rw [h] at he; norm_num at he
    have h1 : s ≠ 1 := by intro h; rw [h] at he; norm_num at he
    rw [centerXi_eq_completed h0 h1] at hf
    have hz : completedRiemannZeta s = 0 :=
      (mul_eq_zero.mp ((div_eq_zero_iff.mp hf).resolve_right (by norm_num))).resolve_left
        (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    refine ⟨by rw [riemannZeta_def_of_ne_zero h0,hz,zero_div],?_,h1⟩
    rintro ⟨n,rfl⟩
    simp at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · rintro ⟨hz,hnt,h1⟩
    have h0 : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hz
      norm_num at hz
    have hg : Gammaℝ s ≠ 0 := by
      intro hG
      obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp hG
      cases n with
      | zero => exact h0 (by simpa using hn)
      | succ n => exact hnt ⟨n, by simpa only [Nat.cast_succ, neg_mul] using hn⟩
    rw [riemannZeta_def_of_ne_zero h0] at hz
    rw [centerXi_eq_completed h0 h1,(div_eq_zero_iff.mp hz).resolve_right hg,
      mul_zero,zero_div]

namespace Counted
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def FullSpectrum (v : ℝ → E) : Prop :=
  ∃ K : Hilb (Index v) →L[ℂ] Hilb (Index v),
    IsCompactOperator K ∧ IsSelfAdjoint K ∧
    (∀ x, ∃ y : (B v).domain, y.val = K x ∧ B v y = x) ∧
    (∀ y : (B v).domain, K (B v y) = y.val) ∧
    HasSum (fun i => ‖entry K i‖^2) (‖v 0‖^2) ∧
    ∀ s : ℂ, let z := -I * (s - 1/2)
      diagonalDet K z = centerXi (s - 1/2) / centerXi 0 ∧
      (NontrivialZero s ↔ ¬ IsUnit (1 - z • K)) ∧
      (NontrivialZero s ↔ ∃ y : (B v).domain, y.val ≠ 0 ∧ B v y = z • y.val)

omit [CompleteSpace E] in
theorem ExactInverse.full {v : ℝ → E} (h : ExactInverse v)
    (hoff : ∀ z : ℂ, z.re ≠ 0 → centerXi z ≠ 0) : FullSpectrum v := by
  obtain ⟨K,hk,ha,_,hl,hr,hs,hp⟩ := h
  refine ⟨K,hk,ha,hl,hr,hs,fun s => ?_⟩
  let z := -I * (s - 1/2)
  obtain ⟨_,hd,he⟩ := hp z
  have hzi : I * z = s - 1/2 := by
    unfold z
    rw [← mul_assoc,mul_neg,I_mul_I,neg_neg,one_mul]
  rw [hzi] at hd he
  have hiff := (full_zero hoff s).symm.trans he
  refine ⟨hd,hiff.trans (pencil_fredholm hk z),hiff.trans ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,hxe⟩
    obtain ⟨y,hy,hy'⟩ := hl x
    refine ⟨y,?_,by rw [hy',hy,hxe]⟩
    intro h0
    rw [← hy,h0,smul_zero] at hxe
    exact hx hxe.symm
  · rintro ⟨y,hy,heq⟩
    refine ⟨y.val,hy,?_⟩
    have hky := hr y
    rw [heq,map_smul] at hky
    exact hky

#print axioms HPGen.full_zero
#print axioms HPGen.pencil_fredholm
#print axioms ExactInverse.full
end Counted
end HPGen

