import HPGenZero
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Identification with the completed zeta function

The only input involving the entire function is on the real Euler tail.
Nonvanishing at the center is not needed. The regularization at s = 1
provides an explicit nonzero value.
-/
noncomputable section
open Complex Filter Topology Set
open scoped ComplexConjugate
namespace HPGen

/-- The entire function ξ(1/2+z)/2, regularized at both poles. -/
def centerXi (z : ℂ) : ℂ :=
  let s : ℂ := 1/2 + z
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 4

theorem centerXi_analytic : AnalyticOnNhd ℂ centerXi univ := by
  have hd : Differentiable ℂ (fun z : ℂ => 1/2 + z) :=
    differentiable_const _ |>.add differentiable_id
  have hd' : Differentiable ℂ centerXi :=
    ((((hd.mul (hd.sub (differentiable_const _))).mul
        (differentiable_completedZeta₀.comp hd)).add (differentiable_const _)).div_const 4)
  exact hd'.differentiableOn.analyticOnNhd isOpen_univ

theorem centerXi_even (z : ℂ) : centerXi (-z) = centerXi z := by
  have he : 1/2 + -z = 1 - (1/2 + z) := by ring
  simp only [centerXi, he, completedRiemannZeta₀_one_sub]
  ring

theorem centerXi_anchor : centerXi (1/2) = 1/4 := by
  have h : (1/2 : ℂ) + 1/2 = 1 := by norm_num
  simp only [centerXi, h, sub_self, mul_zero, zero_mul, zero_add]

theorem centerXi_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    centerXi (s - 1/2) = s * (s-1) * completedRiemannZeta s / 4 := by
  have h : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  simp only [centerXi, show 1/2 + (s - 1/2) = s by ring, completedRiemannZeta_eq]
  field_simp
  ring

theorem centerXi_conj (z : ℂ) : centerXi (conj z) = conj (centerXi z) := by
  have hc (s : ℂ) : completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by
    have he := completedRiemannZeta_conj s
    simp only [completedRiemannZeta_eq, map_sub, map_div₀, map_one] at he
    exact sub_left_inj.mp (sub_left_inj.mp he)
  have key : 1/2 + conj z = conj (1/2 + z) := by simp [map_ofNat]
  simp only [centerXi, key, hc]
  simp [map_ofNat]

def centerXiReal (x : ℝ) : ℝ := (centerXi x).re

theorem centerXiReal_cast (x : ℝ) : (centerXiReal x : ℂ) = centerXi x := by
  have hc := centerXi_conj x
  rw [conj_ofReal] at hc
  exact (conj_eq_iff_re.mp hc.symm)

theorem centerXi_tail {u : ℝ → ℝ}
    (hm : ∀ x : ℝ, 0 < x → HasDerivAt centerXiReal (u x * centerXiReal x) x) :
    ∀ x : ℝ, 1/2 < x → deriv centerXi x = (u x : ℂ) * centerXi x := by
  intro x hx
  have hreal := (hm x (by linarith)).ofReal_comp
  simp only [ofReal_mul, centerXiReal_cast] at hreal
  exact (centerXi_analytic x (mem_univ _)).differentiableAt.hasDerivAt.comp_ofReal.unique hreal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : ℝ → E} {m : ℝ → ℂ}

/-- The actual centered completed function is nonvanishing off the
imaginary axis from the real Euler-tail data of a Gram family. -/
theorem centerXi_ne_off_axis (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0)) (hm : m 0 = 0)
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {z : ℂ} (hRe : z.re ≠ 0) : centerXi z ≠ 0 :=
  no_off_axis_of_tail h ht hc hz hm centerXi_analytic
    (base := 1/2) (by rw [centerXi_anchor]; norm_num) centerXi_even hr hRe

theorem zeta_critical (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0)) (hm : m 0 = 0)
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {s : ℂ} (hpos : 0 < s.re) (hlt : s.re < 1) (hs : riemannZeta s = 0) :
    s.re = 1/2 := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hpos
  have h1 : s ≠ 1 := by rintro rfl; simp at hlt
  rw [riemannZeta_def_of_ne_zero h0] at hs
  have hcomp := (div_eq_zero_iff.mp hs).resolve_right (Gammaℝ_ne_zero_of_re_pos hpos)
  by_contra he
  have hRe : (s - 1/2).re ≠ 0 := by
    simpa [sub_re, sub_eq_zero] using he
  apply centerXi_ne_off_axis h ht hc hz hm hr hRe
  rw [centerXi_eq_completed h0 h1, hcomp, mul_zero, zero_div]

omit [CompleteSpace E] in
/-- On the real axis the Gram law itself forces the central value. -/
theorem Fits.zero_value (h : Fits v m) : m 0 = 0 := by
  have he := h 0 0
  rw [ofReal_zero, zero_add, zero_mul, ← two_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left two_ne_zero

/-- All nontrivial zeros are covered. No result locating the zeros or
assuming a precomputed zero list is used. -/
theorem zeta_critical_all (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (s : ℂ) (hs : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) : s.re = 1/2 := by
  have h0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hs
    norm_num at hs
  have hg : Gammaℝ s ≠ 0 := by
    intro hG
    obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp hG
    cases n with
    | zero => exact h0 (by simpa using hn)
    | succ n => exact hnt ⟨n, by simpa only [Nat.cast_succ, neg_mul] using hn⟩
  rw [riemannZeta_def_of_ne_zero h0] at hs
  have hcomp := (div_eq_zero_iff.mp hs).resolve_right hg
  by_contra he
  have hRe : (s - 1/2).re ≠ 0 := by
    simpa [sub_re, sub_eq_zero] using he
  apply centerXi_ne_off_axis h ht hc hz h.zero_value hr hRe
  rw [centerXi_eq_completed h0 h1, hcomp, mul_zero, zero_div]

#print axioms HPGen.centerXi_conj
#print axioms HPGen.centerXi_tail
#print axioms HPGen.zeta_critical_all
#print axioms HPGen.centerXi_ne_off_axis
#print axioms HPGen.zeta_critical
end HPGen

