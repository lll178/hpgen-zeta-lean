import HPGenGamma
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Complex
namespace HPGen.GammaKernel

theorem W_real_expr (x : ℝ) : W x =
    (↑((1/2+x)^3 * (Real.pi ^ (-(1/2+x)/2) * Real.Gamma ((1/2+x)/2)) / 4 : ℝ) : ℂ) := by
  rw [W, Gammaℝ_def, ofReal_div, ofReal_mul, ofReal_mul, ofReal_cpow Real.pi_pos.le,
    ← Gamma_ofReal]
  push_cast
  rfl

theorem W_real (x : ℝ) : ((W x).re : ℂ) = W x := by
  rw [W_real_expr,ofReal_re]

theorem W_pos {x : ℝ} (hx : 0 ≤ x) : 0 < (W x).re := by
  rw [W_real_expr,ofReal_re]
  have h : 0 < Real.Gamma ((1/2+x)/2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

theorem W_step {x : ℝ} (hx : 0 ≤ x) :
    (W (↑(x+2 : ℝ))).re / (W x).re =
      ((1/2+x+2)/(1/2+x))^3 * ((1/2+x)/2/Real.pi) := by
  apply Complex.ofReal_injective
  rw [ofReal_div, W_real, W_real]
  let y := (1/2 : ℂ) + ↑x
  have hy : 0 < y.re := by dsimp only [y]; rw [add_re,ofReal_re]; norm_num; linarith
  have hn : y ≠ 0 := by intro he; rw [he,zero_re] at hy; exact lt_irrefl _ hy
  have hg := Gammaℝ_ne_zero_of_re_pos hy
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [W,W,ofReal_add,ofReal_ofNat, ← add_assoc, Gammaℝ_add_two hn]
  push_cast
  change ((y+2)^3 * (Gammaℝ y * y / 2 / ↑Real.pi) / 4) / (y^3 * Gammaℝ y / 4) =
    ((y+2)/y)^3 * (y/2/(Real.pi:ℂ))
  field_simp

theorem W_step_le {x : ℝ} (hx : 0 ≤ x) :
    (W (↑(x+2 : ℝ))).re / (W x).re ≤ 125 * (x+1) := by
  rw [W_step hx]
  have ha : (1/2+x+2)/(1/2+x) ≤ 5 :=
    (div_le_iff₀ (by linarith : 0 < 1/2+x)).mpr (by linarith)
  have hb : (1/2+x)/2/Real.pi ≤ x+1 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [mul_nonneg (show 0 ≤ x+1 by linarith) (sub_nonneg.mpr Real.pi_gt_three.le)]
  have hc : ((1/2+x+2)/(1/2+x))^3 ≤ 125 := by
    exact (pow_le_pow_left₀ (by positivity) ha 3).trans (by norm_num)
  exact mul_le_mul hc hb (by positivity) (by norm_num)

#print axioms W_step_le
#print axioms W_pos
end HPGen.GammaKernel

