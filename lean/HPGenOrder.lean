import HPGenAtom

/-! Direct comparison of analytic multiplicities with uncompleted ζ on the line. -/
noncomputable section
open Complex Filter Topology Set
open scoped InnerProductSpace
namespace HPGen

theorem center_order (s : ℂ) (hs : 0 < s.re) (h1 : s ≠ 1) :
    analyticOrderAt riemannZeta s = analyticOrderAt centerXi (s - 1/2) := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  let g : ℂ → ℂ := fun z => z - 1/2
  let b : ℂ → ℂ := fun z => (Gammaℝ z)⁻¹ * 4 / (z * (z-1))
  have hg : AnalyticAt ℂ g s := by unfold g; fun_prop
  have hd : deriv g s ≠ 0 := by simp [g]
  have hxi := (centerXi_analytic (g s) (mem_univ _)).comp hg
  have hG : AnalyticAt ℂ (fun z => (Gammaℝ z)⁻¹) s :=
    (differentiable_Gammaℝ_inv.differentiableOn.analyticOnNhd isOpen_univ) s (mem_univ _)
  have hb : AnalyticAt ℂ b s := by
    apply (hG.mul (analyticAt_const (v := (4:ℂ)))).div
    · fun_prop
    · exact mul_ne_zero h0 (sub_ne_zero.mpr h1)
  have hb0 : b s ≠ 0 := div_ne_zero
    (mul_ne_zero (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)) (by norm_num))
    (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have he : riemannZeta =ᶠ[𝓝 s] (centerXi ∘ g) * b := by
    filter_upwards [continuousAt_id.eventually_ne h0, continuousAt_id.eventually_ne h1] with z hz hz1
    change riemannZeta z = centerXi (z - 1/2) * ((Gammaℝ z)⁻¹ * 4 / (z * (z-1)))
    change z ≠ 0 at hz
    change z ≠ 1 at hz1
    rw [centerXi_eq_completed hz hz1, riemannZeta_def_of_ne_zero hz]
    have hn1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    rw [div_eq_mul_inv (completedRiemannZeta z)]
    field_simp
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hxi hb,
    hb.analyticOrderAt_eq_zero.mpr hb0, add_zero, analyticOrderAt_comp_of_deriv_ne_zero hg hd]

theorem line_order (t : ℝ) :
    analyticOrderNatAt centerXi (t * I) = analyticOrderNatAt riemannZeta (1/2 + t * I) := by
  have he : (1/2 + t * I : ℂ).re = 1/2 := by simp
  have h1 : (1/2 + t * I : ℂ) ≠ 1 := by intro h; rw [h] at he; norm_num at he
  have hp : 0 < (1/2 + t * I : ℂ).re := by rw [he]; norm_num
  simp only [analyticOrderNatAt, center_order _ hp h1, add_sub_cancel_left]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : ℝ → E} {m : ℝ → ℂ}

theorem projection_mass_zeta (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {t : ℝ} (hnt : t ≠ 0) :
    ‖(poleSpace v t).starProjection (v 0)‖^2 =
      (analyticOrderNatAt riemannZeta (1/2 + t * I) : ℝ) / t^2 := by
  rw [projection_mass h ht hc hz hr hnt, line_order]

theorem graph_eigen_iff_zeta (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (t : ℝ) :
    (∃ w : E, w ≠ 0 ∧ (w,(t:ℂ) • w) ∈ (G v).toLinearPMap.graph) ↔
      riemannZeta (1/2 + t * I) = 0 := by
  have he : (1/2 + t * I : ℂ).re = 1/2 := by simp
  have h1 : (1/2 + t * I : ℂ) ≠ 1 := by intro h; rw [h] at he; norm_num at he
  have hp : 0 < (1/2 + t * I : ℂ).re := by rw [he]; norm_num
  have hv := center_order _ hp h1
  rw [add_sub_cancel_left] at hv
  have hzi : AnalyticAt ℂ riemannZeta (1/2 + t * I) := analyticOn_riemannZeta _ h1
  rw [graph_eigen_iff_xi_all h ht hc hz hr]
  apply not_iff_not.mp
  change centerXi (t * I) ≠ 0 ↔ riemannZeta (1/2 + t * I) ≠ 0
  rw [← hzi.analyticOrderAt_eq_zero,
    ← (centerXi_analytic _ (mem_univ _)).analyticOrderAt_eq_zero, hv]

#print axioms HPGen.graph_eigen_iff_zeta
#print axioms HPGen.projection_mass_zeta
end HPGen

