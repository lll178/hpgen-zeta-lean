import HPGenFilter
import HPGenTilt
import HPGenMain

/-! The same causal response gives both the boundary Plancherel value
and the interior Laplace value. No quotient by the completed function occurs. -/
noncomputable section
open Complex MeasureTheory Set
open scoped InnerProductSpace
namespace HPGen
open Moment GammaKernel Laplace

theorem divided_center {z : ℂ} (hz : -1/2 < z.re) :
    Q (z/2) = (W z)⁻¹ * centerXi z := by
  have hf : centerXi z = W z * Q (z/2) := center_eq hz
  rw [hf,inv_mul_cancel_left₀ (W_ne (by linarith))]

theorem transmitted_center {z w : ℂ} (hz : -1/2 < z.re) :
    W z / W w * Q (z/2) = (W w)⁻¹ * centerXi z := by
  have hf : centerXi z = W z * Q (z/2) := center_eq hz
  rw [hf,div_eq_mul_inv]
  ring

def reflectedWave {h : ℝ} (hs : h < 1/2) : Wave half :=
  transmit h (tilt (show h/2 < 1/4 by linarith))

def physicalResponse (h : ℝ) (hh : 0 < h) (hs : h < 1/2) :
    Response angularT h hh where
  g := reflectedWave hs
  C t := (W (2 * ↑t * I + ↑h))⁻¹
  D x := (W (↑x+↑h))⁻¹
  plus := by
    rw [tilt_neg hh]
    filter_upwards [tilt_fourier (show -h/2 < 1/4 by linarith)] with t ht
    rw [ht,show (t:ℂ)*I - ↑(-h/2:ℝ) = (2 * ↑t * I + ↑h) / 2 by push_cast; ring]
    apply divided_center
    simp
    linarith
  minus := by
    have ha : h/2 < 1/4 := by linarith
    filter_upwards [transmit_fourier hh hs (tilt ha), tilt_fourier ha] with t ht hu
    rw [reflectedWave,ht,hu,show (t:ℂ)*I - ↑(h/2:ℝ) = (2 * ↑t * I - ↑h) / 2 by push_cast; ring]
    apply transmitted_center
    simp
    linarith
  direct := by
    intro x hx
    rw [← tilt_zero, tilt_real _ (add_pos hx hh),ofReal_zero,sub_zero,centerXiReal_cast,
      ofReal_add]
    apply divided_center
    rw [add_re,ofReal_re,ofReal_re]
    linarith
  reflected := by
    intro x hx
    rw [reflectedWave, transmit_real hh hs hx, tilt_real _ hx,centerXiReal_cast,
      ofReal_sub,show (x:ℂ)/2 - ↑(h/2:ℝ) = (↑x - ↑h) / 2 by push_cast; ring]
    apply transmitted_center
    rw [sub_re,ofReal_re,ofReal_re]
    linarith

def physical : Transform := Bound.physicalTransform physicalResponse

#print axioms physicalResponse
#print axioms physical
end HPGen

