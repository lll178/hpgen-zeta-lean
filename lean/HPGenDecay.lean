import HPGenSeries
import HPGenEnd
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases

/-!
Real decay from two reflected observations and one fixed arithmetic step.
No derivative asymptotics for the zeta or Gamma functions are required.
-/

noncomputable section
open Filter Topology Set
namespace HPGen
open Moment

variable (B : Transform) (hq : Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half)))
    (hpos : ∀ x, 0 < centerXiReal x)

include hq hpos B in
theorem xiM_ratio_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ xiM x / x := by
  have h := theta_psd hq centerXi_even centerXi_conj (fun x _ => hpos x)
    (xiM_der hpos) probe_gram B.columns 1 (fun _ => x) (fun _ => hx) (fun _ => 1)
  have he : (xiM x + xiM x) / (x + x) = xiM x / x := by field_simp
  simpa [he] using h

include hq hpos B in
theorem xiM_ratio_antitone : AntitoneOn (fun x => xiM x / x) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  let X : Fin 2 → ℝ := ![x,y]
  have hp : ∀ i, 0 < X i := by intro i; fin_cases i <;> simp [X,hx,hy]
  have hh := theta_psd hq centerXi_even centerXi_conj (fun z _ => hpos z)
    (xiM_der hpos) probe_gram B.columns 2 X hp ![(1 : ℂ),-1]
  have hxx : (xiM x + xiM x) / (x+x) = xiM x / x := by field_simp
  have hyy : (xiM y + xiM y) / (y+y) = xiM y / y := by field_simp
  have hyx : (xiM y + xiM x) / (y+x) = (xiM x + xiM y) / (x+y) := by
    rw [add_comm y, add_comm (xiM y)]
  simp [Fin.sum_univ_two, X, hxx,hyy,hyx,-Complex.ofReal_div,-Complex.ofReal_add] at hh
  have he : 0 ≤ (y-x)/(x+y) * (xiM x/x - xiM y/y) := by
    have heq : (y-x)/(x+y) * (xiM x/x - xiM y/y) =
        xiM x/x + xiM y/y - 2 * ((xiM x + xiM y)/(x+y)) := by
      field_simp
      ring
    rw [heq]
    linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he
    (div_pos (sub_pos.mpr h) (add_pos hx hy)))

/-- A single bounded-ratio step of the positive completed function gives
a point of arbitrarily small normalized logarithmic slope. -/
theorem xiM_small (hF : ∀ x, 0 < centerXiReal x)
    (hstep : ∀ {x : ℝ}, 0 ≤ x →
      centerXiReal (x+2) ≤ 125*(x+1)*centerXiReal x)
    {ε : ℝ} (hε : 0 < ε) : ∃ u : ℝ, 0 < u ∧ xiM u / u < ε := by
  have hl := Real.isLittleO_log_id_atTop.bound (show 0 < ε/125 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  let x := max 1 N
  have hx : 1 ≤ x := le_max_left _ _
  have hx' : N ≤ x := le_max_right _ _
  have hx0 : 0 < x := by linarith
  have hlog : Real.log (125*(x+1)) ≤ ε*(x+1) := by
    have h := hN (125*(x+1)) (by linarith)
    rw [id_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < 125*(x+1) by positivity)]
      at h
    exact (le_abs_self _).trans (h.trans_eq (by ring))
  have hd (t : ℝ) : HasDerivAt (fun y => Real.log (centerXiReal y)) (xiM t) t :=
    (Series.xi_deriv t).differentiableAt.hasDerivAt.log (hF t).ne'
  obtain ⟨u,hu,heq⟩ := exists_hasDerivAt_eq_slope (fun y => Real.log (centerXiReal y))
    xiM (show x < x+2 by linarith)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hu0 := hx0.trans hu.1
  refine ⟨u,hu0,(div_lt_iff₀ hu0).mpr ?_⟩
  have h := Real.log_le_log (hF (x+2)) (hstep hx0.le)
  rw [Real.log_mul (show 125*(x+1) ≠ 0 by positivity) (hF x).ne'] at h
  change xiM u = (Real.log (centerXiReal (x+2)) - Real.log (centerXiReal x)) /
      (x+2-x) at heq
  rw [show x+2-x=2 by ring] at heq
  nlinarith [mul_lt_mul_of_pos_left hu.1 hε, mul_le_mul_of_nonneg_left hx hε.le]

theorem xiDecay (B : Transform)
    (hq : Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half)))
    (hpos : ∀ x, 0 < centerXiReal x)
    (hstep : ∀ {x : ℝ}, 0 ≤ x →
      centerXiReal (x+2) ≤ 125*(x+1)*centerXiReal x) :
    Tendsto (fun x => xiM x / x) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact ha.trans_le (xiM_ratio_nonneg B hq hpos hx)
  · intro ε hε
    obtain ⟨u,hu,hs⟩ := xiM_small hpos hstep hε
    filter_upwards [eventually_ge_atTop u] with x hx
    exact lt_of_le_of_lt (xiM_ratio_antitone B hq hpos hu (hu.trans_le hx) hx) hs

#print axioms xiM_ratio_nonneg
#print axioms xiM_ratio_antitone
#print axioms xiM_small
#print axioms xiDecay
end HPGen

