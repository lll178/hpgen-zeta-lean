import HPGenGamma
import HPGenFlow

noncomputable section
open MeasureTheory Set Complex Filter
open scoped InnerProductSpace
namespace HPGen.Moment
open HPGen.GammaKernel

def correct (h : ℝ) (u : Wave half) : Wave half := u - flow (polePart h) u
def transmit (h : ℝ) (u : Wave half) : Wave half :=
  correct h (correct h (correct h (flow (betaPart h) u)))

lemma correct_real {h x : ℝ} (hh : 0 < h) (hx : 0 < x) (u : Wave half) :
    ⟪correct h u, probe x⟫_ℂ = (1 - lap (polePart h) (↑x/2)) * ⟪u,probe x⟫_ℂ := by
  let _ := pole_finite hh
  have hp : ∀ᵐ a ∂polePart h, 0 ≤ a := betaMeasure_causal _ _ _
  rw [correct, inner_sub_left, flow_real hp u hx, sub_mul,one_mul]
  rfl

lemma correct_fourier {h : ℝ} (hh : 0 < h) (u : Wave half) :
    ∀ᵐ w ∂angularMeasure, angularT (correct h u) w =
      (1 - lap (polePart h) (↑w*I)) * angularT u w := by
  let _ := pole_finite hh
  have hp : ∀ᵐ a ∂polePart h, 0 ≤ a := betaMeasure_causal _ _ _
  filter_upwards [flow_angular hp u, Lp.coeFn_sub (angularT u) (angularT (flow (polePart h) u))]
    with w hw he
  rw [correct, map_sub, he, Pi.sub_apply, hw, sub_mul,one_mul]
  rfl

theorem transmit_real {h x : ℝ} (hh : 0 < h) (hs : h < 1/2) (hx : 0 < x) (u : Wave half) :
    ⟪transmit h u,probe x⟫_ℂ = W (↑x-h) / W (↑x+h) * ⟪u,probe x⟫_ℂ := by
  let _ := beta_finite hh hs
  have hp : ∀ᵐ a ∂betaPart h, 0 ≤ a := betaMeasure_causal _ _ _
  have he := shifted_ratio hh hs (↑x/2) (by rw [div_ofNat_re,ofReal_re]; positivity)
  rw [show 2 * ((x : ℂ)/2) = x by ring] at he
  rw [transmit, correct_real hh hx, correct_real hh hx, correct_real hh hx,
    flow_real hp u hx, he, lap, lap]
  ring

theorem transmit_fourier {h : ℝ} (hh : 0 < h) (hs : h < 1/2) (u : Wave half) :
    ∀ᵐ w ∂angularMeasure, angularT (transmit h u) w =
      W (2 * ↑w * I - h) / W (2 * ↑w * I + h) * angularT u w := by
  let _ := beta_finite hh hs
  have hp : ∀ᵐ a ∂betaPart h, 0 ≤ a := betaMeasure_causal _ _ _
  let v := flow (betaPart h) u
  filter_upwards [correct_fourier hh (correct h (correct h v)), correct_fourier hh (correct h v),
    correct_fourier hh v, flow_angular hp u] with w h3 h2 h1 h0
  have he := shifted_ratio hh hs (↑w*I) (by simp)
  change angularT v w = lap (betaPart h) (↑w*I) * angularT u w at h0
  change angularT (correct h (correct h (correct h v))) w = _
  rw [h3,h2,h1,h0,mul_assoc (2 : ℂ) (↑w) I,he]
  ring
#print axioms transmit_fourier
#print axioms transmit_real
end HPGen.Moment

