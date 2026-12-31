import HPGenTail
import HPGenFibre
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A Taylor estimate for the arithmetic source with explicit unit-strip cost. -/
open MeasureTheory Filter Set
open scoped Topology ContDiff
noncomputable section
namespace HPGen.Moment
open HPGen.Bound

def expConst (m : ℕ) : ℝ := 2 * 16^m * (m.factorial : ℝ)

lemma expConst_nonneg (m : ℕ) : 0 ≤ expConst m := by unfold expConst; positivity

theorem source_moment_tail (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u^m * source u ≤ expConst m * Real.exp (-(u/16)) := by
  have h := Real.pow_div_factorial_le_exp (u/16) (show 0 ≤ u/16 by positivity) m
  rw [div_pow] at h
  have hf : 0 < (m.factorial : ℝ) := by positivity
  have hm : u^m ≤ Real.exp (u/16) * (m.factorial : ℝ) * 16^m :=
    (div_le_iff₀ (by positivity)).mp ((div_le_iff₀ hf).mp h)
  refine (mul_le_mul hm (source_exp_tail hu) (source_nonneg _) (by positivity)).trans_eq ?_
  calc
    _ = expConst m * (Real.exp (u/16) * Real.exp (-1/8*u)) := by unfold expConst; ring
    _ = _ := by rw [← Real.exp_add, show u/16 + -1/8*u = -(u/16) by ring]

def taylorError (n : ℕ) (χ : ℝ → ℝ) (c : ℕ → ℝ → ℝ) (t a : ℝ) :=
  χ t * t^n - ∑ j ∈ Finset.range (n+1), c j a * (t-a)^j

def residue (n : ℕ) (b χ : ℝ → ℝ) (c : ℕ → ℝ → ℝ) (t a : ℝ) :=
  taylorError n χ c t a * b a * source (t-a)

lemma residue_integrable {n : ℕ} {χ b : ℝ → ℝ} {c : ℕ → ℝ → ℝ}
    (hb : Continuous b) (hc : ∀ j, Continuous (c j)) (t x y : ℝ) :
    IntegrableOn (residue n b χ c t) (Icc x y) := by
  have h : Continuous (fun a => taylorError n χ c t a * b a) := by
    unfold taylorError
    fun_prop
  unfold residue
  simpa only [mul_comm] using
    (source_integrable.comp_sub_left t).integrableOn.mul_continuousOn h.continuousOn
      (isCompact_Icc (a := x) (b := y))

lemma residue_strip {n T k : ℕ} {χ b : ℝ → ℝ} {c : ℕ → ℝ → ℝ}
    {D : ℝ} (hD : 0 ≤ D)
    (hr : ∀ t a : ℝ, 0 ≤ a → a ≤ t →
      |taylorError n χ c t a| ≤ D/(T+1:ℝ) * (t-a)^(n+1))
    (t : ℝ) {a : ℝ} (ha : a ∈ Icc (k:ℝ) (k+1)) :
    ‖residue n b χ c t a‖ ≤ (D * expConst (n+1) * Real.exp (1/16) / (T+1:ℝ)) *
      (|b a| * tail (k-t)) := by
  have he := expConst_nonneg (n+1)
  by_cases hat : a ≤ t
  · have hk := ha.1.trans hat
    have htail : Real.exp (-((t-a)/16)) ≤ Real.exp (1/16) * tail (k-t) := by
      rw [tail, indicator_of_mem (show (k:ℝ)-t ∈ Iic 0 from sub_nonpos.mpr hk), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [ha.2])
    rw [residue, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (source_nonneg _)]
    have h3 := (source_moment_tail (n+1) (sub_nonneg.mpr hat)).trans
      (mul_le_mul_of_nonneg_left htail he)
    calc
      _ ≤ D/(T+1:ℝ) * (t-a)^(n+1) * |b a| * source (t-a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hr t a ((Nat.cast_nonneg k).trans ha.1) hat) (abs_nonneg _)) (source_nonneg _)
      _ = (D/(T+1:ℝ) * |b a|) * ((t-a)^(n+1) * source (t-a)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ D/(T+1:ℝ)*|b a|)).trans_eq
        (by ring)
  · have hs : source (t-a) = 0 := by
      rw [source, ite_eq_right (mt sub_nonneg.mp hat)]
    rw [residue, hs, mul_zero, norm_zero]
    have ht : 0 ≤ tail (k-t) := indicator_nonneg (fun y _ => (Real.exp_pos _).le) _
    positivity

theorem residue_price {n T : ℕ} {χ b : ℝ → ℝ} {c : ℕ → ℝ → ℝ}
    (hb : Continuous b) (hc : ∀ j, Continuous (c j)) {D : ℝ} (hD : 0 ≤ D)
    (hr : ∀ t a : ℝ, 0 ≤ a → a ≤ t →
      |taylorError n χ c t a| ≤ D/(T+1:ℝ) * (t-a)^(n+1)) (t : ℝ) :
    ‖∫ a in Icc (0:ℝ) ((2*(T+1) : ℕ) : ℝ), residue n b χ c t a‖ ≤
      (D * expConst (n+1) * Real.exp (1/16) / (T+1:ℝ)) * price b T t := by
  let N := 2*(T+1)
  have hI (k : ℕ) (_ : k < N) :
      IntervalIntegrable (residue n b χ c t) volume (k:ℝ) ((k+1:ℕ):ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (show (k:ℝ) ≤ ((k+1:ℕ):ℝ) by push_cast; linarith)).mpr
      (residue_integrable hb hc t _ _)
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (k:ℝ)) hI
  rw [Nat.cast_zero, intervalIntegral.integral_of_le (Nat.cast_nonneg _),
    ← integral_Icc_eq_integral_Ioc] at he
  rw [← he, price, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_of_le (by linarith : (k:ℝ) ≤ k+1),
    ← integral_Icc_eq_integral_Ioc, ← integral_mul_const, ← integral_const_mul]
  exact norm_integral_le_of_norm_le
    (((hb.abs.integrableOn_Icc).mul_const _).const_mul _)
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ ha => residue_strip hD hr t ha)

/-- Taylor coefficients of the cutoff power. -/
def coeff (n : ℕ) (χ : ℝ → ℝ) (j : ℕ) (a : ℝ) :=
  (j.factorial : ℝ)⁻¹ * iteratedDeriv j (fun x => χ x * x^n) a

theorem scalar_error {n T : ℕ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ (fun x => χ x * x^n)) {D : ℝ}
    (hD : ∀ x, |iteratedDeriv (n+1) (fun x => χ x * x^n) x| ≤ D/(T+1:ℝ))
    (t a : ℝ) (_ : 0 ≤ a) (hat : a ≤ t) :
    |taylorError n χ (coeff n χ) t a| ≤ D/(T+1:ℝ) * (t-a)^(n+1) := by
  let p := fun x => χ x * x^n
  have hpoly (s : Set ℝ) (hs : UniqueDiffOn ℝ s) (ha : a ∈ s) :
      taylorError n χ (coeff n χ) t a = p t - taylorWithinEval p n s a t := by
    rw [taylorError, taylor_within_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hs
      (show ContDiffAt ℝ j p a from (hχ.of_le (by simp)).contDiffAt) ha, smul_eq_mul]
    unfold coeff p
    ring
  rcases hat.eq_or_lt with h|h
  · subst t
    rw [hpoly univ uniqueDiffOn_univ (mem_univ _), taylorWithinEval_self]
    simp
  obtain ⟨z,_,hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := p) (n := n)
    h.ne (hχ.of_le (by simp)).contDiffOn
  rw [hpoly _ (uniqueDiffOn_uIcc h.ne) left_mem_uIcc, hz, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (sub_nonneg.mpr h.le), abs_of_nonneg (show (0:ℝ) ≤ (n+1).factorial by positivity)]
  exact (div_le_self (mul_nonneg (abs_nonneg _) (pow_nonneg (sub_nonneg.mpr h.le) _)) (show (1:ℝ) ≤ (n+1).factorial by exact_mod_cast Nat.factorial_pos (n+1))).trans
    (mul_le_mul_of_nonneg_right (hD z) (pow_nonneg (sub_nonneg.mpr h.le) _))

def weighted (n : ℕ) (b : ℝ → ℝ) (χ : ℕ → ℝ → ℝ) (T j : ℕ) (a : ℝ) : ℂ :=
  ↑(coeff n (χ T) j a * b a)

private theorem truncate_exists (x : Wave half) {χ : ℝ → ℝ} (hc : Continuous χ)
    (hχ : ∀ t, χ t ∈ Icc (0:ℝ) 1) :
    ∃ y : Wave half, ∀ᵐ t ∂half, y t = (χ t : ℂ) * x t := by
  have h : MemLp (fun t => (χ t : ℂ) * x t) 2 half := by
    refine (Lp.memLp x).of_le ?_ (ae_of_all _ fun t => ?_)
    · exact ((Complex.measurable_ofReal.comp hc.measurable).aemeasurable.mul
        (Lp.memLp x).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hχ t).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ t).2
  exact ⟨h.toLp _, h.coeFn_toLp⟩

/-- The assumption about translates is an equality of functions a.e., without
a prescribed norm estimate. Taylor's theorem, the exponential source bound,
and the decomposition into unit strips together supply the full price. -/
theorem taylor_local {R : ℝ → Wave half → Wave half} {n : ℕ} {δ d : ℝ}
    {f : ℝ → ℝ} (hf : Window f d)
    {ν : Measure ℝ} (hν : IsProbabilityMeasure ν) (hs : ∀ᵐ a ∂ν, a ∈ Icc 0 δ)
    {χ : ℕ → ℝ → ℝ} (hc : ∀ T, ContDiff ℝ ∞ (χ T))
    (hχ : ∀ T t, χ T t ∈ Icc (0:ℝ) 1) (he : ∀ t, ∀ᶠ T in atTop, χ T t = 1)
    {D : ℝ} (hD : 0 ≤ D)
    (hder : ∀ T x, |iteratedDeriv (n+1) (fun y => χ T y * y^n) x| ≤ D/(T+1:ℝ))
    (hid : ∀ T, ∀ᵐ t ∂half, (χ T t : ℂ) * target R sourceMoment n ν t -
      approx R sourceMoment n half (weighted n (density f) χ) T t =
      ↑(∫ a in Icc (0:ℝ) ((2*(T+1) : ℕ) : ℝ),
        residue n (density f) (χ T) (coeff n (χ T)) t a)) :
    LocalRemainder R n δ f := by
  let x := target R sourceMoment n ν
  choose F hF using fun T => truncate_exists x (hc T).continuous (hχ T)
  have hpow (T : ℕ) : ContDiff ℝ ∞ (fun y => χ T y * y^n) :=
    (hc T).mul (contDiff_id.pow n)
  refine ⟨ν,weighted n (density f) χ,F,D * expConst (n+1) * Real.exp (1/16),
    hν,hs,mul_nonneg (mul_nonneg hD (expConst_nonneg _)) (Real.exp_pos _).le,?_,?_,?_⟩
  · intro T
    filter_upwards [hF T, Lp.coeFn_sub (F T) x] with t hFt hsub
    change ‖(F T - x) t‖ ≤ ‖x t‖
    rw [hsub,Pi.sub_apply,hFt,← sub_one_mul,norm_mul,← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr
      ⟨by linarith [(hχ T t).1], by linarith [(hχ T t).2]⟩)
  · filter_upwards [ae_all_iff.mpr hF,
        ae_all_iff.mpr (fun T => Lp.coeFn_sub (F T) x)] with t hFt hsub
    filter_upwards [he t] with T hT
    change (F T - x) t = 0
    rw [hsub T,Pi.sub_apply,hFt T,hT,Complex.ofReal_one, one_mul,sub_self]
  · intro T
    filter_upwards [Lp.coeFn_sub (F T) (approx R sourceMoment n half
      (weighted n (density f) χ) T), hF T, hid T] with t hsub hFt ht
    rw [hsub,Pi.sub_apply,hFt]
    unfold x at *
    rw [ht, Complex.norm_real]
    exact residue_price (density_continuous hf)
      (fun j => continuous_const.mul ((hpow T).continuous_iteratedDeriv j (by simp)))
      hD (scalar_error (hpow T) (hder T)) t


def baseBump : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
def taper (T : ℕ) (t : ℝ) := baseBump ((T+1:ℝ)⁻¹ * t)

theorem taper_eq (t : ℝ) : ∀ᶠ T in atTop, taper T t = 1 := by
  have hT : Tendsto (fun T : ℕ => (T:ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun T : ℕ => (T+1:ℝ)⁻¹ * t) atTop (𝓝 0) := by
    simpa using hT.inv_tendsto_atTop.mul_const t
  exact baseBump.eventuallyEq_one.comp_tendsto hz

theorem taper_cont (T : ℕ) : ContDiff ℝ ∞ (taper T) :=
  baseBump.contDiff.comp (contDiff_const.mul contDiff_id)

theorem taper_bound (n : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : ℕ) (x : ℝ),
    |iteratedDeriv (n+1) (fun y => taper T y * y^n) x| ≤ D/(T+1:ℝ) := by
  let F : ℝ → ℝ := fun t => baseBump t * t^n
  have hF : ContDiff ℝ ∞ F := baseBump.contDiff.mul (contDiff_id.pow n)
  have hK : HasCompactSupport F :=
    HasCompactSupport.mul_right (f' := fun t : ℝ => t^n) baseBump.hasCompactSupport
  obtain ⟨D,hD,hb⟩ := hK.exists_bound_iteratedFDeriv hF (n+1)
  refine ⟨D,hD,fun T x => ?_⟩
  let a : ℝ := T+1
  have ha : 0 < a := by unfold a; positivity
  have hfun : (fun y => taper T y * y^n) = fun y => a^n * F (a⁻¹ * y) := by
    funext y
    change baseBump (a⁻¹*y) * y^n = a^n * (baseBump (a⁻¹*y) * (a⁻¹*y)^n)
    rw [mul_pow, inv_pow]
    field_simp
  have hd : ContDiff ℝ (↑(n+1:ℕ)) F := hF.of_le (by simp)
  rw [hfun, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hd]
  have b := hb (n+1) le_rfl (a⁻¹*x)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at b
  rw [abs_mul, abs_mul, abs_of_pos (pow_pos ha _), abs_of_pos (pow_pos (inv_pos.mpr ha) _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity))
    (by positivity)).trans_eq ?_
  change a^n * ((a⁻¹)^(n+1) * D) = D/a
  rw [pow_succ, inv_pow]
  field_simp


def edge (T : ℕ) : ℝ := (2*(T+1):ℕ)

lemma taper_zero {T : ℕ} {t : ℝ} (ht : edge T ≤ t) : taper T t = 0 := by
  apply baseBump.zero_of_le_dist
  unfold edge at ht
  push_cast at ht
  rw [Real.dist_eq, sub_zero, ← div_eq_inv_mul]
  apply le_trans _ (le_abs_self _)
  exact (le_div_iff₀ (by positivity)).mpr ht

lemma taper_causal {f : ℝ → ℝ} {d : ℝ} (hf : Window f d) (T : ℕ) (t : ℝ) (n : ℕ) :
    taper T t * (t^n * ∫ a, (t-a) * source (t-a) ∂probability f) =
      ∫ a in Icc 0 (edge T), taper T t * t^n * density f a * source (t-a) := by
  rw [← probability_causal hf t, ← mul_assoc]
  simp_rw [mul_assoc (taper T t * t^n), integral_const_mul]
  rcases le_total (edge T) t with ht|ht
  · simp [taper_zero ht]
  · congr 1
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
      (Icc_subset_Icc_right ht) ?_
    intro a ha
    have hta : ¬0 ≤ t-a := fun h => ha.2 ⟨ha.1.1,sub_nonneg.mp h⟩
    simp [source, hta]

def approxIntegrand (n T : ℕ) (b : ℝ → ℝ) (t a : ℝ) : ℝ :=
  (∑ j ∈ Finset.range (n+1), coeff n (taper T) j a * (t-a)^j) * b a * source (t-a)

lemma approxIntegrable (n T : ℕ) {b : ℝ → ℝ} (hb : Continuous b) (t : ℝ) :
    IntegrableOn (approxIntegrand n T b t) (Icc 0 (edge T)) := by
  have hpow : ContDiff ℝ ∞ (fun x => taper T x * x^n) := (taper_cont T).mul (contDiff_id.pow n)
  have hc (j : ℕ) : Continuous (coeff n (taper T) j) :=
    continuous_const.mul (hpow.continuous_iteratedDeriv j (by simp))
  have h : Continuous (fun a =>
      (∑ j ∈ Finset.range (n+1), coeff n (taper T) j a * (t-a)^j) * b a) := by
    fun_prop
  unfold approxIntegrand
  simpa only [mul_comm] using
    (source_integrable.comp_sub_left t).integrableOn.mul_continuousOn h.continuousOn
      (isCompact_Icc (a := 0) (b := edge T))

lemma residue_formula {f : ℝ → ℝ} {d : ℝ} (hf : Window f d) (T : ℕ) (t : ℝ) (n : ℕ) :
    taper T t * (t^n * ∫ a, (t-a) * source (t-a) ∂probability f) -
      (∫ a in Icc 0 (edge T), approxIntegrand n T (density f) t a) =
      ∫ a in Icc 0 (edge T), residue n (density f) (taper T) (coeff n (taper T)) t a := by
  have h : Continuous (fun a => taper T t * t^n * density f a) :=
    continuous_const.mul (density_continuous hf)
  have hi : IntegrableOn (fun a => taper T t * t^n * density f a * source (t-a))
      (Icc 0 (edge T)) := by
    simpa only [mul_comm] using
      (source_integrable.comp_sub_left t).integrableOn.mul_continuousOn h.continuousOn
        (isCompact_Icc (a := 0) (b := edge T))
  rw [taper_causal hf, ← integral_sub hi (approxIntegrable n T (density_continuous hf) t)]
  apply integral_congr_ae
  filter_upwards with a
  unfold residue taylorError approxIntegrand
  rw [sub_mul, sub_mul]

/-- Only exact Bochner-to-scalar identities remain. The input has no
remainder, upper bound, limit, density statement or positivity claim. -/
structure DelayReads (R : ℝ → Wave half → Wave half) : Prop where
  average : ∀ (f : ℝ → ℝ) (d : ℝ), Window f d → ∀ n : ℕ, ∀ᵐ t ∂half,
    target R sourceMoment n (probability f) t =
      ↑(t^n * ∫ a, (t-a) * source (t-a) ∂probability f)
  finite : ∀ (f : ℝ → ℝ) (d : ℝ), Window f d → ∀ n T : ℕ, ∀ᵐ t ∂half,
    approx R sourceMoment n half (weighted n (density f) taper) T t =
      ↑(∫ a in Icc 0 (edge T), approxIntegrand n T (density f) t a)

theorem local_of_reads {R : ℝ → Wave half → Wave half} (reads : DelayReads R)
    {f : ℝ → ℝ} {d δ : ℝ} (hf : Window f d)
    (hp : IsProbabilityMeasure (probability f)) (hs : ∀ᵐ a ∂probability f, a ∈ Icc 0 δ)
    (n : ℕ) : LocalRemainder R n δ f := by
  obtain ⟨D,hD,hder⟩ := taper_bound n
  refine taylor_local hf hp hs taper_cont
    (fun T t => ⟨baseBump.nonneg, baseBump.le_one⟩) taper_eq hD hder ?_
  intro T
  filter_upwards [reads.average f d hf n, reads.finite f d hf n T] with t h1 h2
  rw [h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_sub, residue_formula hf]
  rfl

/-- Real prime windows and the two exact scalar readouts suffice for dense
generation by the genuine arithmetic source in the unweighted space. -/
theorem source_delay_of_reads {R : ℝ → Wave half →L[ℂ] Wave half}
    (hR : ∀ a ≥ 0, ∀ b ≥ 0, ∀ v, R a (R b v) = R (a+b) v)
    (hc : ∀ v, ContinuousOn (fun a => R a v) (Ici 0))
    (h0 : ∀ v, R 0 v = v)
    (reads : DelayReads (fun a => R a))
    (hw : ∀ d : ℝ, 0 < d → ∃ (f : ℝ → ℝ) (Y C : ℝ), RealWindow f d Y C) :
    Dense (Submodule.span ℂ (Set.range fun a : Ici (0:ℝ) => R a (sourceMoment 0)) :
      Set (Wave half)) := by
  apply source_delay_of_local hR hc h0
  intro n δ hδ
  obtain ⟨f,Y,C,hf⟩ := hw (δ/4) (by positivity)
  obtain ⟨g,Z,B,hg,hu,hp,hs,_⟩ := prepare hf
  rw [show 4 * (δ/4) = δ by ring] at hs
  exact ⟨g,_,Z,B,hg,hu,local_of_reads reads hg hp hs n⟩


/-- The finite integral of the Taylor approximation ends exactly at edge T.
No assumption of compact support of an unknown coefficient is needed. -/
theorem weighted_vanish {T : ℕ} {a : ℝ} (ha : edge T < a)
    (n j : ℕ) (b : ℝ → ℝ) : weighted n b taper T j a = 0 := by
  have hz : (fun x => taper T x * x^n) =ᶠ[𝓝 a] (0 : ℝ → ℝ) := by
    filter_upwards [lt_mem_nhds ha] with x hx
    rw [taper_zero hx.le, zero_mul]
    rfl
  rw [weighted, coeff, hz.iteratedDeriv_eq j, iteratedDeriv_const_zero, mul_zero,
    zero_mul, Complex.ofReal_zero]

theorem weighted_integral {R : ℝ → Wave half → Wave half} (b : ℝ → ℝ)
    (n T j : ℕ) (v : Wave half) :
    (∫ a, weighted n b taper T j a • R a v ∂half) =
      ∫ a in Icc 0 (edge T), weighted n b taper T j a • R a v := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
  intro a ha
  have h : edge T < a := lt_of_not_ge (fun he => ha.2 ⟨ha.1,he⟩)
  rw [weighted_vanish h, zero_smul]

/-- Normalized compact-fibre input to actual L² density. -/
theorem source_delay_of_capacity {R : ℝ → Wave half →L[ℂ] Wave half}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hR : ∀ a ≥ 0, ∀ b ≥ 0, ∀ v, R a (R b v) = R (a+b) v)
    (hc : ∀ v, ContinuousOn (fun a => R a v) (Ici 0))
    (h0 : ∀ v, R 0 v = v)
    (reads : DelayReads (fun a => R a)) (cap : Capacity μ) :
    Dense (Submodule.span ℂ (Set.range fun a : Ici (0:ℝ) => R a (sourceMoment 0)) :
      Set (Wave half)) := by
  refine source_delay_of_reads hR hc h0 reads ?_
  intro d hd
  obtain ⟨W⟩ := cap d hd
  exact ⟨W.u,W.Y,W.C,W.real_window⟩

end HPGen.Moment
#print axioms HPGen.Moment.source_delay_of_capacity

