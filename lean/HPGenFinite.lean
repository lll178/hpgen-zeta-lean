import HPGenTaylor
import HPGenShift
import Mathlib.Analysis.Calculus.Deriv.Support

open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace HPGen.Moment
open HPGen.Bound

/-- Compactly supported Taylor data on the entire line, including negative times. -/
theorem coeff_compact (n T j : ℕ) : HasCompactSupport (coeff n (taper T) j) := by
  have hb : HasCompactSupport (taper T) :=
    baseBump.hasCompactSupport.comp_smul (c := (T+1:ℝ)⁻¹) (by positivity)
  have hd : HasCompactSupport (iteratedDeriv j (fun x => taper T x * x^n)) := by
    induction j with
    | zero =>
      rw [iteratedDeriv_zero]
      exact hb.mul_right (f' := fun x => x^n)
    | succ j ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv
  exact hd.mul_left (f := fun _ => (j.factorial : ℝ)⁻¹)

theorem weighted_compact (b : ℝ → ℝ) (n T j : ℕ) :
    HasCompactSupport (weighted n b taper T j) :=
  ((coeff_compact n T j).mul_right (f' := b)).comp_left (g := Complex.ofReal)
    Complex.ofReal_zero

lemma coeff_continuous (n T j : ℕ) : Continuous (coeff n (taper T) j) := by
  have hpow : ContDiff ℝ ∞ (fun x => taper T x * x^n) :=
    (taper_cont T).mul (contDiff_id.pow n)
  exact continuous_const.mul (hpow.continuous_iteratedDeriv j (by simp))

theorem weighted_continuous {b : ℝ → ℝ} (hb : Continuous b) (n T j : ℕ) :
    Continuous (weighted n b taper T j) :=
  Complex.continuous_ofReal.comp ((coeff_continuous n T j).mul hb)

private def row (n T : ℕ) (b : ℝ → ℝ) (t : ℝ) (j : ℕ) (a : ℝ) :=
  coeff n (taper T) j a * (t-a)^j * b a * source (t-a)

private theorem row_integrable (n T : ℕ) {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ)
    (j : ℕ) : IntegrableOn (row n T b t j) (Icc 0 (edge T)) := by
  have h : Continuous (fun a => coeff n (taper T) j a * (t-a)^j * b a) :=
    ((coeff_continuous n T j).mul ((continuous_const.sub continuous_id).pow j)).mul hb
  unfold row
  simpa only [mul_comm] using
    (source_integrable.comp_sub_left t).integrableOn.mul_continuousOn h.continuousOn
      (isCompact_Icc (a := 0) (b := edge T))

private lemma row_read (n T : ℕ) (b : ℝ → ℝ) (t : ℝ) (j : ℕ) :
    (∫ a, weighted n b taper T j a *
      ((source (t-a) : ℂ) * ((t-a:ℝ):ℂ)^j) ∂half) =
      ↑(∫ a in Icc 0 (edge T), row n T b t j a) := by
  rw [← integral_complex_ofReal]
  have he : (∫ a, weighted n b taper T j a *
      ((source (t-a) : ℂ) * ((t-a:ℝ):ℂ)^j) ∂half) =
      ∫ a in Icc 0 (edge T), weighted n b taper T j a *
         ((source (t-a) : ℂ) * ((t-a:ℝ):ℂ)^j) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
    intro a ha
    have h : edge T < a := lt_of_not_ge (fun he => ha.2 ⟨ha.1,he⟩)
    rw [weighted_vanish h, zero_mul]
  rw [he]
  apply integral_congr_ae
  filter_upwards with a
  simp only [row,weighted,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

/-- Finite Taylor readout from a single compact-test convolution interface. -/
theorem finite_read
    (h : ∀ (g : ℝ → ℂ) (k : ℕ), Continuous g → HasCompactSupport g →
      ∀ᵐ t ∂half, (∫ a, g a • R a (sourceMoment k) ∂half) t =
        ∫ a, g a * ((source (t-a) : ℂ) * ((t-a:ℝ):ℂ)^k) ∂half)
    (f : ℝ → ℝ) (d : ℝ) (hf : Window f d) (n T : ℕ) :
    ∀ᵐ t ∂half,
      approx (fun a => R a) sourceMoment n half (weighted n (density f) taper) T t =
        ↑(∫ a in Icc 0 (edge T), approxIntegrand n T (density f) t a) := by
  let u : ℕ → Wave half := fun j =>
    ∫ a, weighted n (density f) taper T j a • R a (sourceMoment j) ∂half
  have hk : ∀ᵐ t ∂half, ∀ j : ℕ,
      u j t = ↑(∫ a in Icc 0 (edge T), row n T (density f) t j a) := by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [h _ j (weighted_continuous (density_continuous hf) n T j)
      (weighted_compact _ _ _ _)] with t ht
    exact ht.trans (row_read _ _ _ _ _)
  filter_upwards [Lp.coeFn_finsetSum (Finset.range (n+1)) u,hk] with t hsum hrows
  have hh : approxIntegrand n T (density f) t =
      fun a => ∑ j ∈ Finset.range (n+1), row n T (density f) t j a := by
    funext a
    simp only [approxIntegrand,row,Finset.sum_mul]
  change (∑ j ∈ Finset.range (n+1), u j) t = _
  rw [hsum,Finset.sum_apply,hh,integral_finsetSum _
    (fun j _ => row_integrable n T (density_continuous hf) t j),Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun j _ => hrows j)


/-- The very same compact-test interface gives the moving probability average.
Its density converts both integrals to the half-axis with no extra readout axiom. -/
theorem probability_test_of_compact
    (h : ∀ (g : ℝ → ℂ) (k : ℕ), Continuous g → HasCompactSupport g →
      ∀ᵐ t ∂half, (∫ a, g a • R a (sourceMoment k) ∂half) t =
        ∫ a, g a * ((source (t-a) : ℂ) * ((t-a:ℝ):ℂ)^k) ∂half)
    {f : ℝ → ℝ} {d : ℝ} (hf : Window f d)
    (g : ℝ → ℂ) (k : ℕ) (hg : Continuous g) :
    ∀ᵐ t ∂half, (∫ a, g a • R a (sourceMoment k) ∂probability f) t =
      ∫ a, g a * ((source (t-a) : ℂ) * ((t-a:ℝ):ℂ)^k) ∂probability f := by
  let w (a : ℝ) := (smooth f a : ℂ) * g a
  have hw : Continuous w := (Complex.continuous_ofReal.comp (smooth_cont hf.cont)).mul hg
  have hK : HasCompactSupport (smooth f) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (smooth_support hf)
  have hs : HasCompactSupport w :=
    (hK.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right (f' := g)
  have hz (a : ℝ) (ha : a ∉ Ici (0:ℝ)) : w a = 0 := by
    have h0 : smooth f a = 0 := not_ne_iff.mp fun hn => ha ((smooth_support hf hn).1)
    simp [w,h0]
  rw [probability_read hf]
  have he : (fun a => smooth f a • g a • R a (sourceMoment k)) =
      fun a => w a • R a (sourceMoment k) := by
    funext a
    rw [← smul_assoc]
    simp [w,Complex.real_smul]
  rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici 0)
    (f := fun a => w a • R a (sourceMoment k)) (fun a ha => by rw [hz a ha,zero_smul])]
  filter_upwards [h w k hw hs] with t ht
  rw [ht, probability_read hf]
  unfold half
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun a ha => by rw [hz a ha, zero_mul])]
  apply integral_congr_ae
  filter_upwards with a
  simp [w,Complex.real_smul,mul_assoc]

#print axioms HPGen.Moment.probability_test_of_compact
#print axioms HPGen.Moment.finite_read
end HPGen.Moment
