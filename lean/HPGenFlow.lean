import HPGenIntegral

noncomputable section
open MeasureTheory Set Complex Filter
open scoped InnerProductSpace ComplexConjugate
namespace HPGen.Moment
def flow (μ : Measure ℝ) (u : Wave half) : Wave half :=
  ∫ a, R a u ∂μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem flow_int (hμ : ∀ᵐ a ∂μ, 0 ≤ a) (u : Wave half) :
    Integrable (fun a => R a u) μ := by
  refine (integrable_const ‖u‖).mono' (R_continuous _).aestronglyMeasurable ?_
  filter_upwards [hμ] with a ha using (R_norm a ha u).le

theorem flow_real (hμ : ∀ᵐ a ∂μ, 0 ≤ a) (u : Wave half) {x : ℝ} (hx : 0 < x) :
    ⟪flow μ u,probe x⟫_ℂ =
      (∫ a : ℝ, Complex.exp (-(↑x / 2) * ↑a) ∂μ) * ⟪u,probe x⟫_ℂ := by
  rw [flow, ← inner_conj_symm, ← integral_inner (flow_int hμ u), ← integral_conj,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hμ] with a ha
  rw [inner_conj_symm, delay_laplace ha hx (R a) (R_value a), Complex.ofReal_exp]
  push_cast
  rw [neg_div]

private theorem prod_phase (μ : Measure ℝ) [IsFiniteMeasure μ] (v : Whole)
    (s : Set ℝ) (hs : volume s < ⊤) :
    Integrable (Function.uncurry fun a w => phase a w * v w)
      (μ.prod (volume.restrict s)) := by
  have hc : Continuous (fun p : ℝ × ℝ => phase p.1 p.2) := by unfold phase; fun_prop
  have hv := integrableOn_Lp_of_measure_ne_top v fact_one_le_two_ennreal.elim hs.ne
  apply ((integrable_const (μ := μ) (1 : ℝ)).mul_prod hv.norm).mono'
    (hc.aestronglyMeasurable.mul ((Lp.stronglyMeasurable v).comp_measurable
      measurable_snd).aestronglyMeasurable)
  exact ae_of_all _ fun p => by simp [norm_phase]

theorem flow_fourier (hμ : ∀ᵐ a ∂μ, 0 ≤ a) (u : Wave half) :
    ∀ᵐ w ∂volume, fourierT (flow μ u) w =
      (∫ a, phase a w ∂μ) * fourierT u w := by
  let v := fourierT u
  let K := fun a w => phase a w * v w
  have he (w : ℝ) : (∫ a, phase a w ∂μ) * fourierT u w = ∫ a, K a w ∂μ :=
    (integral_mul_const _ _).symm
  simp_rw [he]
  have hint : Integrable (fun a => fourierT (R a u)) μ := (fourierT.toContinuousLinearMap.integrable_comp (flow_int hμ u))
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s _ hs
    exact integrableOn_Lp_of_measure_ne_top _ fact_one_le_two_ennreal.elim hs.ne
  · exact fun s _ hs => (prod_phase μ v s hs).integral_prod_right
  intro s hs hfin
  let p := indicatorConstLp 2 hs hfin.ne (1 : ℂ)
  have eq (y : Whole) : ⟪p,y⟫_ℂ = ∫ w in s, y w := by
    simpa [RCLike.inner_apply] using
      L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ hs hfin.ne (1 : ℂ) y
  unfold K
  rw [← eq,flow, ← fourierT.integral_comp_comm, ← integral_inner hint,
    ← integral_integral_swap (prod_phase μ v s hfin)]
  apply integral_congr_ae
  filter_upwards [hμ] with a ha
  rw [eq]
  exact integral_congr_ae (ae_restrict_of_ae (fourier_shift a ha u))

theorem flow_angular (hμ : ∀ᵐ a ∂μ, 0 ≤ a) (u : Wave half) :
    ∀ᵐ w ∂angularMeasure, angularT (flow μ u) w =
      (∫ a : ℝ, Complex.exp (-(↑w * I) * ↑a) ∂μ) * angularT u w := by
  filter_upwards [angularT_ae (flow μ u),angularT_ae u,
    angular_preserving.quasiMeasurePreserving.ae (flow_fourier hμ u)] with w hu hv hf
  rw [hu,hv,hf]
  refine congrArg (fun z : ℂ => z * fourierT u (w / (2 * Real.pi))) ?_
  apply integral_congr_ae
  refine ae_of_all _ fun a => ?_
  change phase a (w / (2 * Real.pi)) = Complex.exp (-(↑w * I) * ↑a)
  unfold phase
  rw [show -2 * Real.pi * a * (w / (2 * Real.pi)) = -a * w by field_simp]
  push_cast
  ring_nf

#print axioms flow_real
#print axioms flow_angular
end HPGen.Moment

