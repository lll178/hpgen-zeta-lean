import HPGenJets
import HPGenTheta
import HPGenXi

/-! From two physical columns to the completed zeta function.
No full-axis positivity, spectrum, or zero-location hypothesis is a field. -/
noncomputable section
open Complex Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace HPGen

structure Axis (m : ℝ → ℝ) (L : ℝ → ℝ → ℝ) where
  pos : ∀ x, 0 < centerXiReal x
  der : ∀ x, 0 < x → HasDerivAt centerXiReal (m x * centerXiReal x) x
  law : ∀ x y, (x+y) * L x y = m x + m y
  series : Jets (fun x y => centerXiReal x * centerXiReal y * L x y)
  decay : Tendsto (fun x => m x / x) atTop (𝓝 0)

variable {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

theorem Axis.cont (a : Axis m L) : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := by
  have hF : Continuous centerXiReal :=
    Complex.continuous_re.comp (centerXi_analytic.continuous.comp Complex.continuous_ofReal)
  have hp := a.series.cont 0 0
  rw [a.series.base] at hp
  have hne (p : ℝ × ℝ) : centerXiReal p.1 * centerXiReal p.2 ≠ 0 :=
    (mul_pos (a.pos _) (a.pos _)).ne'
  refine (hp.div ((hF.comp continuous_fst).mul (hF.comp continuous_snd)) hne).congr ?_
  intro p
  exact mul_div_cancel_left₀ _ (hne p)

theorem Axis.symm (a : Axis m L) (x y : ℝ) : L x y = L y x := by
  have he (u : ℝ) (hu : u ≠ -y) : L u y = L y u := by
    apply mul_left_cancel₀ (show u+y ≠ 0 from fun e => hu (eq_neg_of_add_eq_zero_left e))
    rw [a.law, add_comm u y, a.law, add_comm]
  by_cases h : x = -y
  · subst x
    have h1 := (a.cont.comp (continuous_id.prodMk (continuous_const (y := y)))).tendsto (-y)
    have h2 := (a.cont.comp ((continuous_const (y := y)).prodMk continuous_id)).tendsto (-y)
    have heq : ∀ᶠ u in 𝓝[≠] (-y), L u y = L y u := by
      filter_upwards [self_mem_nhdsWithin] with u hu using he u hu
    exact tendsto_nhds_unique ((h1.mono_left nhdsWithin_le_nhds).congr' heq)
      (h2.mono_left nhdsWithin_le_nhds)
  exact he x h

theorem Axis.vanish (a : Axis m L) : Tendsto (fun x => L x x) atTop (𝓝 0) := by
  refine a.decay.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  apply (div_eq_iff hx.ne').mpr
  linarith [a.law x x]

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {e : ℝ → E} {q : ι → E} {μ : Measure ℝ} {T : E →ₗᵢ[ℂ] Lp ℂ 2 μ}

theorem theta_joint (a : Axis m L)
    (hq : Dense (Submodule.span ℂ (Set.range q) : Set E))
    (he : ∀ x y, 0 < x → 0 < y → ⟪e x, e y⟫_ℂ = ↑((2:ℝ)/(x+y)))
    (cols : ∀ h : ℝ, 0 < h → h < 1/2 →
      ThetaColumns q centerXiReal centerXi e μ T h) : Joint L := by
  apply joint_of_positive (fun x => (a.pos x).ne') a.series
  intro n x hx
  have heq (i j : Fin n) : L (x i) (x j) = (m (x i) + m (x j)) / (x i + x j) := by
    rw [← a.law, mul_div_cancel_left₀ _ (add_pos (hx i) (hx j)).ne']
  unfold Table
  simp only [heq]
  exact theta_psd hq centerXi_even centerXi_conj (fun t _ => a.pos t) a.der he cols n x hx

/-- One joint conclusion in the constructed kernel space, including the genuine
zeta function. All arithmetic and analytic inputs are upstream of this definition. -/
def Spectral (L : ℝ → ℝ → ℝ) (m : ℝ → ℝ) : Prop :=
  ∃ hL : Fact (liftL L).PosSemidef,
    letI : Fact (liftL L).PosSemidef := hL
    IsSelfAdjoint (G (vec L)).toLinearPMap ∧
    (∀ x : ℝ, x ≠ 0 → ∃ p ∈ (G (vec L)).toLinearPMap.graph,
      (x : ℂ) • p.1 - I • p.2 = vec L 0 ∧
      ⟪vec L 0, p.1⟫_ℂ = (L 0 0 : ℂ) / (x : ℂ) - m x / (x : ℂ)^2) ∧
    (∀ z : ℂ, z.re ≠ 0 → centerXi z ≠ 0) ∧
    (∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1/2)

theorem Axis.spectral (a : Axis m L) (hj : Joint L) : Spectral L m := by
  let : Fact (liftL L).PosSemidef := ⟨hj.operator a.symm⟩
  have hh := vec_fits a.law
  have ht : Total (vec L) := vec_total
  have hc := vec_cont a.cont
  have hz := vec_lim a.vanish
  have hr := centerXi_tail a.der
  refine ⟨inferInstance,difference_selfAdjoint hh ht hc hz,?_,?_,?_⟩
  · intro x hx
    simpa only [vec_inner] using real_readout hh ht hz hh.zero_value x hx
  · exact fun _ h => centerXi_ne_off_axis hh ht hc hz hh.zero_value hr h
  · exact zeta_critical_all hh ht hc hz hr

theorem theta_spectral (a : Axis m L)
    (hq : Dense (Submodule.span ℂ (Set.range q) : Set E))
    (he : ∀ x y, 0 < x → 0 < y → ⟪e x, e y⟫_ℂ = ↑((2:ℝ)/(x+y)))
    (cols : ∀ h : ℝ, 0 < h → h < 1/2 →
      ThetaColumns q centerXiReal centerXi e μ T h) : Spectral L m :=
  a.spectral (theta_joint a hq he cols)

#print axioms theta_joint
#print axioms theta_spectral
end HPGen
