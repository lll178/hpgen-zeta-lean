import HPGenTaylor

/-! Exact binomial moment reassembly for the arithmetic smoothing law. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace HPGen.Moment
open HPGen.Bound

private lemma weighted_source_int {d : ℝ} {f : ℝ → ℝ} (hf : Window f d)
    {w : ℝ → ℝ} (hw : Continuous w) (t : ℝ) :
    Integrable (fun a => w a * source (t-a)) (probability f) := by
  unfold probability
  rw [integrable_withDensity_iff_integrable_smul' (smooth_cont hf.cont).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (smooth_nonneg hf _), smul_eq_mul]
  have hs : Function.support (fun a => smooth f a * (w a * source (t-a))) ⊆ Icc 0 (2*d) := by
    intro a ha
    apply smooth_support hf
    exact fun he => ha (show smooth f a * (w a * source (t-a)) = 0 by rw [he, zero_mul])
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  have hi := (source_integrable.comp_sub_left t).integrableOn.mul_continuousOn
    ((smooth_cont hf.cont).mul hw).continuousOn (isCompact_Icc (a := 0) (b := 2*d))
  refine hi.congr (ae_of_all _ fun a => ?_)
  change source (t-a) * (smooth f a * w a) = smooth f a * (w a * source (t-a))
  ring

def binRow (n j : ℕ) (a : ℝ) : ℝ := (n.choose j : ℝ) * a^(n-j)

private lemma binRow_cont (n j : ℕ) : Continuous (binRow n j) := by
  unfold binRow
  fun_prop

private lemma scalar_average {d : ℝ} {f : ℝ → ℝ} (hf : Window f d) (n : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range (n+1), ∫ a, binRow n j a * (source (t-a) * (t-a)^(j+1))
      ∂probability f) = t^n * ∫ a, (t-a) * source (t-a) ∂probability f := by
  have hi (j : ℕ) (_ : j ∈ Finset.range (n+1)) : Integrable
      (fun a => binRow n j a * (source (t-a) * (t-a)^(j+1))) (probability f) := by
    have hc : Continuous (fun a => binRow n j a * (t-a)^(j+1)) :=
      (binRow_cont n j).mul ((continuous_const.sub continuous_id).pow _)
    exact (weighted_source_int hf hc t).congr (ae_of_all _ fun a => by ring)
  rw [← integral_finsetSum _ hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  have h := add_pow (t-a) a n
  rw [sub_add_cancel] at h
  rw [h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by unfold binRow; ring

private def row (R : ℝ → Wave half → Wave half) (f : ℝ → ℝ) (n j : ℕ) : Wave half :=
  ∫ a, (binRow n j a : ℂ) • R a (sourceMoment (j+1)) ∂probability f

private lemma target_sum (R : ℝ → Wave half → Wave half) (f : ℝ → ℝ) (n : ℕ) :
    target R sourceMoment n (probability f) =
      ∑ j ∈ Finset.range (n+1), row R f n j := by
  rw [Finset.sum_range_succ, add_comm]
  unfold target row binRow
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, Complex.ofReal_one, one_smul]

theorem delay_average {R : ℝ → Wave half → Wave half} {f : ℝ → ℝ} {d : ℝ}
    (hf : Window f d)
    (hread : ∀ (g : ℝ → ℂ) (k : ℕ), Continuous g → ∀ᵐ t ∂half,
      (∫ a, g a • R a (sourceMoment k) ∂probability f) t =
      ∫ a, g a * ((source (t-a) : ℂ) * ((t-a:ℝ):ℂ)^k) ∂probability f)
    (n : ℕ) : ∀ᵐ t ∂half, target R sourceMoment n (probability f) t =
      ↑(t^n * ∫ a, (t-a) * source (t-a) ∂probability f) := by
  rw [target_sum]
  have hr (j : ℕ) : ∀ᵐ t ∂half, row R f n j t =
      ↑(∫ a, binRow n j a * (source (t-a) * (t-a)^(j+1)) ∂probability f) := by
    filter_upwards [hread (fun a => (binRow n j a : ℂ)) (j+1)
      (Complex.continuous_ofReal.comp (binRow_cont n j))] with t ht
    rw [row, ht, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  filter_upwards [ae_all_iff.mpr hr, Lp.coeFn_finsetSum (Finset.range (n+1))
    (row R f n)] with t ht hs
  rw [hs, Finset.sum_apply, ← scalar_average hf, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => ht j

end HPGen.Moment
#print axioms HPGen.Moment.delay_average

