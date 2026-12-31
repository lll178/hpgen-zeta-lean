import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter ProbabilityTheory
open scoped Topology ENNReal ComplexInnerProductSpace

noncomputable section
namespace HPGen.Moment

/-- Equality of power moments determines a finite measure on the real line when
both measures have an open interval of exponential moments about zero. -/
theorem ext_moments {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : 0 ∈ interior (integrableExpSet id μ))
    (hν : 0 ∈ interior (integrableExpSet id ν))
    (hm : ∀ n : ℕ, (∫ t : ℝ, t ^ n ∂μ) = ∫ t : ℝ, t ^ n ∂ν) :
    μ = ν := by
  let U := {z : ℂ | z.re ∈ interior (integrableExpSet id μ) ∩
      interior (integrableExpSet id ν)}
  have h0 : (0 : ℂ) ∈ U := ⟨hμ, hν⟩
  have hconn : IsPreconnected U :=
    ((convex_integrableExpSet.interior.inter convex_integrableExpSet.interior).linear_preimage
      Complex.reLm).isPreconnected
  have a : AnalyticOnNhd ℂ (complexMGF id μ) U :=
    fun z hz => analyticAt_complexMGF hz.1
  have b : AnalyticOnNhd ℂ (complexMGF id ν) U :=
    fun z hz => analyticAt_complexMGF hz.2
  have dc : ∀ n : ℕ, iteratedDeriv n (complexMGF id μ) 0 =
      iteratedDeriv n (complexMGF id ν) 0 := by
    intro n
    rw [iteratedDeriv_complexMGF h0.1, iteratedDeriv_complexMGF h0.2]
    simpa only [id_eq, zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow,
      integral_complex_ofReal] using congrArg Complex.ofReal (hm n)
  have hs := (a 0 h0).hasFPowerSeriesAt
  simp_rw [dc] at hs
  have hloc : complexMGF id μ =ᶠ[𝓝 0] complexMGF id ν := by
    filter_upwards [hs.eventually_hasSum_sub, (b 0 h0).hasFPowerSeriesAt.eventually_hasSum_sub]
      with z h1 h2 using h1.unique h2
  have heq := a.eqOn_of_preconnected_of_eventuallyEq b hconn h0 hloc
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  exact heq (by simp [U, hμ, hν])

private lemma max_mul_integrable {μ : Measure ℝ} {g u : ℝ → ℝ}
    (hg : AEMeasurable g μ) (hu : AEMeasurable u μ)
    (h : Integrable (fun t => g t * u t) μ) :
    Integrable (fun t => max (g t) 0 * u t) μ := by
  refine h.mono ?_ ?_
  · exact ((hg.sup aemeasurable_const).mul hu).aestronglyMeasurable
  · filter_upwards with t
    rcases le_total 0 (g t) with ht | ht
    · simp [max_eq_left ht]
    · rw [max_eq_right ht, zero_mul, norm_zero]; exact norm_nonneg _

private lemma mem_exp_of_weight {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : AEMeasurable g μ)
    (h : ∀ᶠ a : ℝ in 𝓝 0, Integrable (fun t => g t * Real.exp (a * t)) μ) :
    0 ∈ interior (integrableExpSet id (μ.withDensity (fun x => ENNReal.ofReal (g x)))) := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h] with a ha
  change Integrable (fun t => Real.exp (a * t)) _
  rw [integrable_withDensity_iff_integrable_smul₀' hg.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  exact max_mul_integrable hg (by fun_prop) ha

/-- A signed integrable density with a two-sided exponential moment is
determined by all its moments. The two measures are formed from the same
density, even if the reference measure is not finite. -/
theorem real_zero_of_moments {μ : Measure ℝ} [SigmaFinite μ] {g : ℝ → ℝ}
    (he : ∀ᶠ a : ℝ in 𝓝 0, Integrable (fun t => g t * Real.exp (a * t)) μ)
    (hi : ∀ n : ℕ, Integrable (fun t => g t * t ^ n) μ)
    (hm : ∀ n : ℕ, (∫ t, g t * t ^ n ∂μ) = 0) :
    g =ᵐ[μ] 0 := by
  have hg : Integrable g μ := by simpa using hi 0
  have hp := hg.aemeasurable
  have hn : AEMeasurable (fun t => -g t) μ := hp.neg
  have := isFiniteMeasure_withDensity_ofReal hg.hasFiniteIntegral
  have := isFiniteMeasure_withDensity_ofReal hg.neg.hasFiniteIntegral
  have hmeas : μ.withDensity (fun t => ENNReal.ofReal (g t)) =
      μ.withDensity (fun t => ENNReal.ofReal (-g t)) := by
    apply ext_moments (mem_exp_of_weight hp he) (mem_exp_of_weight hn ?_)
    · intro n
      rw [integral_withDensity_eq_integral_toReal_smul₀ hp.ennreal_ofReal
            (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
          integral_withDensity_eq_integral_toReal_smul₀ hn.ennreal_ofReal
            (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
      simp only [ENNReal.toReal_ofReal', smul_eq_mul]
      have h1 := max_mul_integrable hp (u := fun t => t ^ n) (by fun_prop) (hi n)
      have h2 := max_mul_integrable hn (u := fun t => t ^ n) (by fun_prop)
        (by simp only [neg_mul]; exact (hi n).neg)
      rw [← sub_eq_zero, ← integral_sub h1 h2]
      refine Eq.trans ?_ (hm n)
      apply integral_congr_ae
      filter_upwards with t
      rw [← sub_mul]
      rcases le_total 0 (g t) with ht | ht
      · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
      · simp [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
    · filter_upwards [he] with a ha
      simp only [neg_mul]; exact ha.neg
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hp.ennreal_ofReal
    hn.ennreal_ofReal).mp hmeas] with t ht
  have h := congrArg ENNReal.toReal ht
  simp only [ENNReal.toReal_ofReal'] at h
  change g t = 0
  rcases le_total 0 (g t) with h0 | h0
  · rwa [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)] at h
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)] at h
    linarith

theorem complex_zero_of_moments {μ : Measure ℝ} [SigmaFinite μ] {g : ℝ → ℂ}
    (he : ∀ᶠ a : ℝ in 𝓝 0, Integrable (fun t => g t * (Real.exp (a * t) : ℂ)) μ)
    (hi : ∀ n : ℕ, Integrable (fun t => g t * (t : ℂ) ^ n) μ)
    (hm : ∀ n : ℕ, (∫ t, g t * (t : ℂ) ^ n ∂μ) = 0) :
    g =ᵐ[μ] 0 := by
  have hr : (fun t => (g t).re) =ᵐ[μ] 0 := by
    apply real_zero_of_moments
    · filter_upwards [he] with a ha
      simpa [Complex.mul_re, -Complex.ofReal_exp] using ha.re
    · intro n
      simpa [← Complex.ofReal_pow, Complex.mul_re] using (hi n).re
    · intro n
      have h := integral_re (hi n)
      rw [hm n] at h
      simpa [← Complex.ofReal_pow, Complex.mul_re] using h
  have hi' : (fun t => (g t).im) =ᵐ[μ] 0 := by
    apply real_zero_of_moments
    · filter_upwards [he] with a ha
      simpa [Complex.mul_im, -Complex.ofReal_exp] using ha.im
    · intro n
      simpa [← Complex.ofReal_pow, Complex.mul_im] using (hi n).im
    · intro n
      have h := integral_im (hi n)
      rw [hm n] at h
      simpa [← Complex.ofReal_pow, Complex.mul_im] using h
  filter_upwards [hr, hi'] with t ht h't using Complex.ext ht h't

/-- Actual L² totality. In applications μ is Lebesgue measure restricted to
the positive half-axis and q is the real arithmetic source. -/
theorem total_of_moments {μ : Measure ℝ} [SigmaFinite μ]
    {q : ℝ → ℝ} {u : ℕ → Lp ℂ 2 μ} {M : Submodule ℂ (Lp ℂ 2 μ)}
    (hM : IsClosed (M : Set (Lp ℂ 2 μ)))
    (hmem : ∀ n, u n ∈ M)
    (hu : ∀ n, ∀ᵐ t ∂μ, u n t = (q t : ℂ) * (t : ℂ) ^ n)
    (hq : ∀ᵐ t ∂μ, q t ≠ 0)
    (he : ∀ᶠ a : ℝ in 𝓝 0, MemLp (fun t => (q t : ℂ) * (Real.exp (a*t) : ℂ)) 2 μ) :
    M = ⊤ := by
  have : CompleteSpace M := hM.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro g hg
  let v (t : ℝ) := g t * (q t : ℂ)
  have he' : ∀ᶠ a : ℝ in 𝓝 0, Integrable (fun t => v t * (Real.exp (a*t) : ℂ)) μ := by
    filter_upwards [he] with a ha
    exact ((Lp.memLp g).integrable_mul ha).congr (ae_of_all _ fun t => (mul_assoc ..).symm)
  have ha (n : ℕ) : (fun t => ⟪u n t, g t⟫) =ᵐ[μ] fun t => v t * (t : ℂ) ^ n := by
    filter_upwards [hu n] with t ht
    simp [RCLike.inner_apply, ht, v, mul_assoc]
  have hv : v =ᵐ[μ] 0 := by
    refine complex_zero_of_moments he' (fun n => (L2.integrable_inner (u n) g).congr (ha n)) ?_
    intro n
    rw [← integral_congr_ae (ha n), ← L2.inner_def]
    exact (M.mem_orthogonal g).mp hg (u n) (hmem n)
  rw [Submodule.mem_bot]
  apply Lp.ext
  filter_upwards [hv, hq, Lp.coeFn_zero ℂ 2 μ] with t ht hq' hzero
  rw [hzero]
  exact (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast hq')

section Cutoff
variable {μ : Measure ℝ}

private lemma sq_integrable (v : Lp ℂ 2 μ) : Integrable (fun t => ‖v t‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v)

private lemma norm_sq (v : Lp ℂ 2 μ) : ‖v‖ ^ 2 = ∫ t, ‖v t‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
  simp only [inner_self_eq_norm_sq]

/-- On the original, unweighted L² space a uniform L¹ bound and a
vanishing sup bound give strong convergence. -/
theorem cutoff_error (v : ℕ → Lp ℂ 2 μ) {C : ℝ}
    (h1 : ∀ T, Integrable (fun t => ‖v T t‖) μ)
    (h2 : ∀ T, (∫ t, ‖v T t‖ ∂μ) ≤ C)
    (h3 : ∀ T, ∀ᵐ t ∂μ, ‖v T t‖ ≤ C / (T + 1 : ℝ)) :
    Tendsto v atTop (𝓝 0) := by
  have hC := (integral_nonneg (f := fun t => ‖v 0 t‖) (fun _ => norm_nonneg _)).trans (h2 0)
  have hb (T : ℕ) : ‖v T‖ ^ 2 ≤ (C / (T + 1 : ℝ)) * C := by
    have ht : 0 ≤ C / (T + 1 : ℝ) := by positivity
    rw [norm_sq]
    apply le_trans _ (mul_le_mul_of_nonneg_left (h2 T) ht)
    rw [← integral_const_mul]
    apply integral_mono_ae (sq_integrable _) ((h1 T).const_mul _)
    filter_upwards [h3 T] with t ht'
    rw [sq]
    exact mul_le_mul_of_nonneg_right ht' (norm_nonneg _)
  have ht : Tendsto (fun T : ℕ => (T:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun T => ‖v T‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using (ht.const_div_atTop C).mul_const C)
      (fun T => sq_nonneg _) hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hsq.sqrt

/-- A compact cutoff which is eventually one at each point acts strongly on
a fixed vector. No assumption that it preserves the delay span is made. -/
theorem cutoff_strong (f : ℕ → Lp ℂ 2 μ) (v : Lp ℂ 2 μ)
    (hb : ∀ T, ∀ᵐ t ∂μ, ‖(f T - v) t‖ ≤ ‖v t‖)
    (hs : ∀ᵐ t ∂μ, ∀ᶠ T : ℕ in atTop, (f T - v) t = 0) :
    Tendsto f atTop (𝓝 v) := by
  have hz : Tendsto (fun T => ∫ t, ‖(f T - v) t‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (sq_integrable v) ?_
    · exact .of_forall fun T => (sq_integrable (f T - v)).1
    · refine .of_forall fun T => ?_
      filter_upwards [hb T] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ht _
    · filter_upwards [hs] with t ht
      apply tendsto_const_nhds.congr'
      filter_upwards [ht] with T hT
      rw [hT, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← norm_sq] at hz
  simpa using hz.sqrt
end Cutoff

section Closure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- All scalar weighted averages of admissible delays lie in the same closed
subspace. Integrability is not needed here because an undefined Bochner
integral is zero. The compact probability average used later is integrable. -/
theorem delay_integral_mem {M : Submodule ℂ E} (hM : IsClosed (M : Set E))
    {R : ℝ → E → E} (hR : ∀ a ≥ 0, ∀ v ∈ M, R a v ∈ M)
    {ν : Measure ℝ} (hs : ∀ᵐ a ∂ν, 0 ≤ a)
    (w : ℝ → ℂ) {v : E} (hv : v ∈ M) :
    (∫ a, w a • R a v ∂ν) ∈ M := by
  have : CompleteSpace M := hM.completeSpace_coe
  by_cases hi : Integrable (fun a => w a • R a v) ν
  · rw [← M.orthogonal_orthogonal]
    apply (Mᗮ.mem_orthogonal _).mpr
    intro g hg
    rw [← integral_inner hi g]
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with a ha
    exact (M.mem_orthogonal' g).mp hg _ (M.smul_mem _ (hR a ha v hv))
  · rw [integral_undef hi]
    exact M.zero_mem

/-- Shrink after taking the large-cutoff limit. The probability measure may
change arbitrarily at each scale and for each vector. -/
theorem remove_window {M : Submodule ℂ E} (hM : IsClosed (M : Set E))
    {R : ℝ → E → E} (hc : ∀ v, ContinuousOn (fun a => R a v) (Set.Ici 0))
    (h0 : ∀ v, R 0 v = v) {v : E}
    (hw : ∀ δ : ℝ, 0 < δ → ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ᵐ a ∂ν, a ∈ Set.Icc 0 δ) ∧ (∫ a, R a v ∂ν) ∈ M) : v ∈ M := by
  rw [← SetLike.mem_coe, ← hM.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ :=
    Metric.continuousWithinAt_iff.mp (hc v 0 Set.self_mem_Ici) (ε/2) (half_pos hε)
  obtain ⟨ν,hν,hs,hm⟩ := hw (δ/2) (half_pos hδ)
  refine ⟨_,hm,?_⟩
  have hi : Integrable (fun a => R a v) ν := by
    have h := ((hc v).mono (Set.Icc_subset_Ici_self (a := δ/2))).integrableOn_compact
      (μ := ν) isCompact_Icc
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at h
  have hb : ∀ᵐ a ∂ν, ‖R a v - v‖ ≤ ε/2 := by
    filter_upwards [hs] with a ha
    have ha' : dist a 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ha.1]
      exact lt_of_le_of_lt ha.2 (half_lt_self hδ)
    have h := hclose ha.1 ha'
    rw [h0, dist_eq_norm] at h
    exact h.le
  have h := norm_integral_le_of_norm_le_const hb
  rw [integral_sub hi (integrable_const v)] at h
  simp only [integral_const, probReal_univ, one_smul, mul_one] at h
  rw [dist_comm, dist_eq_norm]
  exact h.trans_lt (half_lt_self hε)
end Closure

section Induction
variable {μ : Measure ℝ}

abbrev Wave (μ : Measure ℝ) := Lp ℂ 2 μ

/-- The binomial expansion of Xⁿ(ν ∗ Xq) for u_j = Xʲq.
The term with j = n is the first one we have to recover. -/
def target (R : ℝ → Wave μ → Wave μ) (u : ℕ → Wave μ) (n : ℕ) (ν : Measure ℝ) : Wave μ :=
  (∫ a, R a (u (n+1)) ∂ν) +
    ∑ j ∈ Finset.range n, ∫ a, ((n.choose j : ℂ) * (a : ℂ) ^ (n - j)) • R a (u (j+1)) ∂ν

/-- The finite Taylor sum. For a smoothed signed density b on the half-line,
use β = volume.restrict (Ici 0), w T j a = b(a) F_T^(j)(a) / j!. -/
def approx (R : ℝ → Wave μ → Wave μ) (u : ℕ → Wave μ) (n : ℕ)
    (β : Measure ℝ) (w : ℕ → ℕ → ℝ → ℂ) (T : ℕ) : Wave μ :=
  ∑ j ∈ Finset.range (n+1), ∫ a, w T j a • R a (u j) ∂β

/-- Concrete estimates to be supplied by the convolution calculation.
No closed space, distance to a space, spectral positivity or density occurs
in this input. C may depend on both the degree and the selected window. -/
def CutoffBounds (R : ℝ → Wave μ → Wave μ) (u : ℕ → Wave μ) (n : ℕ) (δ : ℝ) : Prop :=
  ∃ (ν β : Measure ℝ) (w : ℕ → ℕ → ℝ → ℂ) (f : ℕ → Wave μ) (C : ℝ),
    IsProbabilityMeasure ν ∧ (∀ᵐ a ∂ν, a ∈ Set.Icc 0 δ) ∧ (∀ᵐ a ∂β, 0 ≤ a) ∧
    (∀ T, ∀ᵐ t ∂μ, ‖(f T - target R u n ν) t‖ ≤ ‖target R u n ν t‖) ∧
    (∀ᵐ t ∂μ, ∀ᶠ T : ℕ in atTop, (f T - target R u n ν) t = 0) ∧
    (∀ T, Integrable (fun t => ‖(f T - approx R u n β w T) t‖) μ) ∧
    (∀ T, (∫ t, ‖(f T - approx R u n β w T) t‖ ∂μ) ≤ C) ∧
    (∀ T, ∀ᵐ t ∂μ, ‖(f T - approx R u n β w T) t‖ ≤ C / (T + 1 : ℝ))

theorem all_moments {M : Submodule ℂ (Wave μ)} {R : ℝ → Wave μ → Wave μ}
    {u : ℕ → Wave μ} (hM : IsClosed (M : Set (Wave μ))) (hbase : u 0 ∈ M)
    (hR : ∀ a ≥ 0, ∀ v ∈ M, R a v ∈ M)
    (hc : ∀ v, ContinuousOn (fun a => R a v) (Set.Ici 0))
    (h0 : ∀ v, R 0 v = v)
    (hb : ∀ n, ∀ δ : ℝ, 0 < δ → CutoffBounds R u n δ) :
    ∀ n, u n ∈ M := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact hbase
    | succ n =>
      apply remove_window hM hc h0
      intro δ hδ
      obtain ⟨ν,β,w,f,C,hν,hs,hs',h1,h2,h3,h4,h5⟩ := hb n δ hδ
      refine ⟨ν,hν,hs,?_⟩
      have hs0 : ∀ᵐ a ∂ν, 0 ≤ a := hs.mono fun _ ha => ha.1
      have ht := cutoff_strong f (target R u n ν) h1 h2
      have he := cutoff_error (fun T => f T - approx R u n β w T) h3 h4 h5
      have hv : Tendsto (approx R u n β w) atTop (𝓝 (target R u n ν)) := by
        simpa only [sub_sub_cancel, sub_zero] using ht.sub he
      have hy : target R u n ν ∈ M := by
        apply hM.mem_of_tendsto hv
        refine .of_forall fun T => ?_
        unfold approx
        exact M.sum_mem fun j hj => delay_integral_mem hM hR hs' _ (ih j (Finset.mem_range.mp hj))
      unfold target at hy
      apply (M.add_mem_iff_left ?_).mp hy
      exact M.sum_mem fun j hj => delay_integral_mem hM hR hs0 _
        (ih (j+1) (Nat.succ_lt_succ (Finset.mem_range.mp hj)))

theorem total_of_cutoffs [SigmaFinite μ] {M : Submodule ℂ (Wave μ)}
    {R : ℝ → Wave μ → Wave μ} {u : ℕ → Wave μ} {q : ℝ → ℝ}
    (hM : IsClosed (M : Set (Wave μ))) (hbase : u 0 ∈ M)
    (hR : ∀ a ≥ 0, ∀ v ∈ M, R a v ∈ M)
    (hc : ∀ v, ContinuousOn (fun a => R a v) (Set.Ici 0))
    (h0 : ∀ v, R 0 v = v)
    (hb : ∀ n, ∀ δ : ℝ, 0 < δ → CutoffBounds R u n δ)
    (hu : ∀ n, ∀ᵐ t ∂μ, u n t = (q t : ℂ) * (t : ℂ) ^ n)
    (hq : ∀ᵐ t ∂μ, q t ≠ 0)
    (he : ∀ᶠ a : ℝ in 𝓝 0, MemLp (fun t => (q t : ℂ) * (Real.exp (a*t) : ℂ)) 2 μ) :
    M = ⊤ :=
  total_of_moments hM (all_moments hM hbase hR hc h0 hb) hu hq he


/-- Dense span in the exact format needed for the reflected frame.
Delay invariance of the closed span follows from the semigroup law. -/
theorem delay_total [SigmaFinite μ] {R : ℝ → Wave μ →L[ℂ] Wave μ}
    {u : ℕ → Wave μ} {q : ℝ → ℝ}
    (hR : ∀ a ≥ 0, ∀ b ≥ 0, ∀ v, R a (R b v) = R (a+b) v)
    (hc : ∀ v, ContinuousOn (fun a => R a v) (Set.Ici 0))
    (h0 : ∀ v, R 0 v = v)
    (hb : ∀ n, ∀ δ : ℝ, 0 < δ → CutoffBounds (fun a => R a) u n δ)
    (hu : ∀ n, ∀ᵐ t ∂μ, u n t = (q t : ℂ) * (t : ℂ) ^ n)
    (hq : ∀ᵐ t ∂μ, q t ≠ 0)
    (he : ∀ᶠ a : ℝ in 𝓝 0, MemLp (fun t => (q t : ℂ) * (Real.exp (a*t) : ℂ)) 2 μ) :
    Dense (Submodule.span ℂ (Set.range fun a : Set.Ici (0:ℝ) => R a (u 0)) : Set (Wave μ)) := by
  let S := Set.range fun a : Set.Ici (0:ℝ) => R a (u 0)
  let L := Submodule.span ℂ S
  have hb0 : u 0 ∈ L.topologicalClosure := by
    apply L.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨⟨0,Set.self_mem_Ici⟩,h0 _⟩
  have hs (a : ℝ) (ha : 0 ≤ a) : Set.MapsTo (R a) (L : Set (Wave μ)) L := by
    intro x hx
    change x ∈ Submodule.span ℂ S at hx
    change R a x ∈ L
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b,rfl⟩ := hz
      apply Submodule.subset_span
      exact ⟨⟨a+b, add_nonneg ha b.2⟩, (hR a ha b b.2 (u 0)).symm⟩
    | zero => rw [map_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
    | smul k x _ hx => rw [map_smul]; exact L.smul_mem k hx
  have htop := total_of_cutoffs L.isClosed_topologicalClosure hb0
    (R := fun a => R a) (fun a ha _ hx => map_mem_closure (R a).continuous hx (hs a ha))
    hc h0 hb hu hq he
  intro x
  change x ∈ L.topologicalClosure
  rw [htop]
  trivial

end Induction
end HPGen.Moment
#print axioms HPGen.Moment.delay_total

