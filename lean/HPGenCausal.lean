import HPGenBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
The exact causal identity at finite time. The two continuous boundary terms are
combined by one integration by parts, and the discrete terms collapse by summing
the von Mangoldt weights over all divisors of the *same* integer.
-/

noncomputable section
open MeasureTheory Real Set ArithmeticFunction
namespace HPGen.Bound

variable {f : ℝ → ℝ} {d t u : ℝ}

def delay (n : ℕ) := 2 * Real.log n

def terms (t : ℝ) := Finset.Ioc 0 ⌊Real.exp (t/2)⌋₊

lemma mem_terms {n : ℕ} : n ∈ terms t ↔ 0 < n ∧ delay n ≤ t := by
  unfold terms delay
  rw [Finset.mem_Ioc]
  refine and_congr_right fun hn => ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.le_floor_iff (Real.exp_pos (t/2)).le, ← Real.log_le_iff_le_exp hn']
  constructor <;> intro h <;> linarith

lemma delay_nonneg (n : ℕ) : 0 ≤ delay n :=
  mul_nonneg (by norm_num) (Real.log_natCast_nonneg n)

lemma delay_mul {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    delay (n*k) = delay n + delay k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [delay, Nat.cast_mul, Real.log_mul hn'.ne' hk'.ne', mul_add]

def piece (g : ℝ → ℝ) (u : ℝ) := ∫ a in (0 : ℝ)..u, g a * (1-(u-a)/2)

def untwist (k : ℝ → ℝ) (a : ℝ) := Real.exp (a/4) * k a

lemma untwist_cont {k : ℝ → ℝ} (hk : Continuous k) : Continuous (untwist k) :=
  (Real.continuous_exp.comp (continuous_id.div_const 4)).mul hk


/-- Disintegrate an arbitrary continuous causal test against the integer source. -/
theorem source_kernel {k : ℝ → ℝ} (hk : Continuous k) :
    (∫ a in Icc 0 t, k a * source (t-a)) =
      1/2 * Real.exp (-t/4) * ∑ n ∈ terms t, piece (untwist k) (t-delay n) := by
  let g : ℕ → ℝ → ℝ := fun n a => untwist k a * (1-(t-delay n-a)/2)
  let F : ℕ → ℝ → ℝ := fun n => (Icc 0 (t-delay n)).indicator (g n)
  have hgi (n : ℕ) : Continuous (g n) := (untwist_cont hk).mul
    (continuous_const.sub ((continuous_const.sub continuous_id).div_const 2))
  have hfi (n : ℕ) (_ : n ∈ terms t) : IntegrableOn (F n) (Icc 0 t) :=
    (hgi n).integrableOn_Icc.indicator measurableSet_Icc
  have hs (a : ℝ) (ha : a ∈ Icc 0 t) :
      k a * source (t-a) = 1/2 * Real.exp (-t/4) * ∑ n ∈ terms t, F n a := by
    have hfilter : (terms t).filter (fun n => a ∈ Icc 0 (t-delay n)) = terms (t-a) := by
      ext n
      rw [Finset.mem_filter, mem_terms, mem_terms, Set.mem_Icc]
      constructor
      · rintro ⟨⟨hn,_⟩,_,ha'⟩
        exact ⟨hn, by linarith⟩
      · rintro ⟨hn,h⟩
        exact ⟨⟨hn,by linarith [ha.1]⟩,ha.1,by linarith⟩
    have hsum : (∑ n ∈ terms t, F n a) = ∑ n ∈ terms (t-a), g n a := by
      rw [← hfilter, Finset.sum_filter]
      simp only [F, Set.indicator_apply]
    rw [hsum, source_as_sum (sub_nonneg.mpr ha.2),
      show -(t-a)/4 = -t/4+a/4 by ring, Real.exp_add, ← mul_assoc,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    dsimp [g, untwist, delay]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc hs, integral_const_mul, integral_finsetSum _ hfi]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hsub : Icc 0 (t-delay n) ⊆ Icc 0 t := Icc_subset_Icc le_rfl
    (sub_le_self _ (delay_nonneg n))
  have hn' := (mem_terms.mp hn).2
  unfold F piece
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hsub,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (sub_nonneg.mpr hn')]

/-- Simultaneous regrouping. The finite triangular domain is sent to the divisors
of the integers up to the same time, exactly including the upper endpoint. -/
theorem common_divisors (W : ℝ → ℝ) :
    (∑ n ∈ terms t, ∑ k ∈ terms (t-delay n), vonMangoldt k * W (t-delay n-delay k)) =
      ∑ m ∈ terms t, Real.log m * W (t-delay m) := by
  have hR : (∑ m ∈ terms t, Real.log m * W (t-delay m)) =
      ∑ m ∈ terms t, ∑ k ∈ m.divisors, vonMangoldt k * W (t-delay m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul, vonMangoldt_sum]
  rw [hR, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1*p.2,p.2⟩) (fun p _ => ⟨p.1/p.2,p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,k⟩ hp
    obtain ⟨hn,hk⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hn0,_⟩ := mem_terms.mp hn
    obtain ⟨hk0,hk'⟩ := mem_terms.mp hk
    change delay k ≤ t-delay n at hk'
    have hm : 0 < n*k := Nat.mul_pos hn0 hk0
    exact Finset.mem_sigma.mpr
      ⟨mem_terms.mpr ⟨hm, by rw [delay_mul hn0 hk0]; linarith⟩,
       Nat.mem_divisors.mpr ⟨dvd_mul_left k n, hm.ne'⟩⟩
  · rintro ⟨m,k⟩ hp
    obtain ⟨hm,hk⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hm0,hm'⟩ := mem_terms.mp hm
    have hk0 := Nat.pos_of_mem_divisors hk
    have hd := (Nat.mem_divisors.mp hk).1
    have hn0 : 0 < m/k := Nat.div_pos (Nat.le_of_dvd hm0 hd) hk0
    have he : delay m = delay (m/k) + delay k :=
      (congrArg delay (Nat.div_mul_cancel hd)).symm.trans (delay_mul hn0 hk0)
    change delay m ≤ t at hm'
    exact Finset.mem_sigma.mpr
      ⟨mem_terms.mpr ⟨hn0, by linarith [delay_nonneg k]⟩,
       mem_terms.mpr ⟨hk0, by linarith⟩⟩
  · rintro ⟨n,k⟩ hp
    have hk0 : 0 < k := (mem_terms.mp (Finset.mem_sigma.mp hp).2).1
    simp only [Nat.mul_div_cancel n hk0]
  · rintro ⟨m,k⟩ hp
    have hd : k ∣ m := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1
    simp only [Nat.div_mul_cancel hd]
  · rintro ⟨n,k⟩ hp
    obtain ⟨hn,hk⟩ := Finset.mem_sigma.mp hp
    have hn0 : 0 < n := (mem_terms.mp hn).1
    have hk0 : 0 < k := (mem_terms.mp hk).1
    dsimp
    rw [delay_mul hn0 hk0, sub_add_eq_sub_sub]

lemma band_deriv {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (band g) (g (-x/2) / 2) x := by
  have h := intervalIntegral.integral_hasDerivAt_left
    (hg.intervalIntegrable (-x/2) 0) (hg.stronglyMeasurableAtFilter volume _)
    hg.continuousAt
  have h' := h.comp x ((hasDerivAt_id' x).neg.div_const 2)
  rw [show g (-x/2) / 2 = -g (-x/2) * (-1/2) by ring]
  exact h'

def boundary (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  2 * band f a - Real.exp (a/2) * band (fun v => Real.exp v * f v) a

def pull (f : ℝ → ℝ) (a : ℝ) : ℝ := f (-a/2)

theorem boundary_cont (hf : Continuous f) : Continuous (boundary f) :=
  (continuous_const.mul (band_continuous hf)).sub
    ((Real.continuous_exp.comp (continuous_id.div_const 2)).mul
      (band_continuous (Real.continuous_exp.mul hf)))

theorem pull_cont (hf : Continuous f) : Continuous (pull f) :=
  hf.comp (continuous_id.neg.div_const 2)

/-- Derivative of a common primitive. The two moving endpoints cancel against
the time factor before integration. -/
theorem boundary_piece (hf : Continuous f) (u : ℝ) :
    piece (boundary f) u = piece (fun a => pull f a * ((u-a)/2)) u := by
  let g := fun v => Real.exp v * f v
  let r := fun x => (u-x)/2
  let J := fun x => band f x * (2 * (r x)^2 - 4 * r x) +
                    band g x * (2 * r x * Real.exp (x/2))
  let D := fun x => boundary f x * (1-r x) - pull f x * r x * (1-r x)
  have hJ (x : ℝ) : HasDerivAt J (D x) x := by
    have hr : HasDerivAt r (-1/2) x := ((hasDerivAt_id' x).const_sub u).div_const 2
    have h1 := (band_deriv hf x).mul
      (((hr.fun_pow 2).const_mul 2).sub (hr.const_mul 4))
    have h2 := (band_deriv (Real.continuous_exp.mul hf) x).mul
      ((hr.const_mul 2).mul ((hasDerivAt_id' x).div_const 2).exp)
    have hexp : Real.exp (-x/2) * Real.exp (x/2) = 1 := by
      rw [← Real.exp_add, show -x/2+x/2=0 by ring, Real.exp_zero]
    convert h1.add h2 using 1
    dsimp [D, boundary, pull]
    linear_combination -(r x * f (-x/2)) * hexp
  have hr : Continuous r := (continuous_const.sub continuous_id).div_const 2
  have hA : Continuous (fun x => boundary f x * (1-r x)) := (boundary_cont hf).mul (continuous_const.sub hr)
  have hB : Continuous (fun x => pull f x * r x * (1-r x)) := ((pull_cont hf).mul hr).mul (continuous_const.sub hr)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u)
    (fun x _ => hJ x) ((hA.sub hB).intervalIntegrable _ _)
  dsimp [D] at he
  rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)] at he
  have hzero : J u - J 0 = 0 := by simp [J, r, band]
  rw [hzero] at he
  exact sub_eq_zero.mp he

def stream (f : ℝ → ℝ) (a : ℝ) := powerSum f (a/2)

theorem stream_cont (hf : Window f d) : Continuous (stream f) :=
  (power_continuous hf).comp (continuous_id.div_const 2)

lemma stream_finite (hf : Window f d) {a : ℝ} (ha : a ≤ u) :
    stream f a = ∑ n ∈ terms u, vonMangoldt n * pull f (a-delay n) := by
  have he n : pull f (a-delay n) = f (Real.log n - a/2) := by
    unfold pull delay
    congr 1
    ring
  simp_rw [he]
  unfold stream powerSum
  refine Finset.sum_subset ?_ ?_
  · exact Finset.Ioc_subset_Ioc le_rfl (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))
  · intro n hn hn'
    have hpos := (mem_terms.mp hn).1
    have hlt : a < delay n :=
      lt_of_not_ge fun h => hn' (mem_terms.mpr ⟨hpos,h⟩)
    unfold delay at hlt
    rw [hf.supp _ (fun hz => by linarith [hz.2]), mul_zero]

lemma shift_integral (hf : Window f d) {v : ℝ} (hv : 0 ≤ v) :
    (∫ a in (0 : ℝ)..u, pull f (a-v) * (1 - (u-a)/2)) = piece (pull f) (u-v) := by
  let g : ℝ → ℝ := fun a => pull f (a-v) * (1 - (u-a)/2)
  have hg : Continuous g := ((pull_cont hf.cont).comp (continuous_id.sub continuous_const)).mul
    (continuous_const.sub ((continuous_const.sub continuous_id).div_const 2))
  have hzero : (∫ a in (0 : ℝ)..v, g a) = 0 := by
    rw [intervalIntegral.integral_of_le hv, integral_Ioc_eq_integral_Ioo]
    have h : Set.EqOn g (fun _ => (0:ℝ)) (Ioo 0 v) := by
      intro a ha
      dsimp [g,pull]
      rw [hf.supp _ (fun hz => by linarith [ha.2,hz.2]),zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo h]
    simp
  change (∫ a in (0 : ℝ)..u, g a) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 v) (hg.intervalIntegrable v u), hzero, zero_add]
  have he := intervalIntegral.integral_comp_add_right (a := 0) (b := u-v) g v
  rw [zero_add, sub_add_cancel] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro a _
  dsimp [g]
  rw [add_sub_cancel_right, show u-(a+v) = u-v-a by ring]

theorem stream_piece (hf : Window f d) (hu : 0 ≤ u) :
    piece (stream f) u =
      ∑ n ∈ terms u, vonMangoldt n * piece (pull f) (u-delay n) := by
  let F := fun (n : ℕ) (a : ℝ) => vonMangoldt n *
    (pull f (a-delay n) * (1-(u-a)/2))
  have hc (n : ℕ) : Continuous (F n) :=
    continuous_const.mul (((pull_cont hf.cont).comp (continuous_id.sub continuous_const)).mul
      (continuous_const.sub ((continuous_const.sub continuous_id).div_const 2)))
  have he : Set.EqOn (fun a => stream f a * (1-(u-a)/2))
      (fun a => ∑ n ∈ terms u, F n a) (uIcc 0 u) := by
    rw [uIcc_of_le hu]
    intro a ha
    dsimp only
    rw [stream_finite hf ha.2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  unfold piece
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_finsetSum
    (fun i _ => (hc i).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp [F]
  rw [intervalIntegral.integral_const_mul,
    shift_integral hf (delay_nonneg n)]
  rfl

lemma piece_add {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) :
    piece (fun a => g a + h a) u = piece g u + piece h u := by
  have hc : Continuous (fun a => 1-(u-a)/2) :=
    continuous_const.sub ((continuous_const.sub continuous_id).div_const 2)
  unfold piece
  simp only [add_mul]
  exact intervalIntegral.integral_add ((hg.mul hc).intervalIntegrable 0 u)
    ((hh.mul hc).intervalIntegrable 0 u)

lemma piece_const_mul (c : ℝ) (g : ℝ → ℝ) :
    piece (fun a => c * g a) u = c * piece g u := by
  unfold piece
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]

lemma density_decompose :
    untwist (density f) = fun a => boundary f a + stream f a := by
  ext a
  have h1 : Real.exp (a/4) * Real.exp (-a/4) = 1 := by
    rw [← Real.exp_add, show a/4+-a/4=0 by ring, Real.exp_zero]
  have h2 : Real.exp (a/4) * Real.exp (a/4) = Real.exp (a/2) := by
    rw [← Real.exp_add, show a/4+a/4=a/2 by ring]
  unfold untwist density boundary stream
  rw [mul_sub, ← mul_assoc, h1, one_mul, ← mul_assoc, h2]
  ring

lemma smooth_cont (hf : Continuous f) : Continuous (smooth f) :=
  (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const 4))).mul
    (hf.comp (continuous_id.neg.div_const 2))

lemma smooth_piece (hf : Continuous f) (n : ℕ) :
    piece (untwist (fun a => smooth f a * (t-a))) (t-delay n) =
      piece (boundary f) (t-delay n) + Real.log n * piece (pull f) (t-delay n) := by
  have he : untwist (fun a => smooth f a * (t-a)) = fun a =>
      pull f a * ((t-delay n-a)/2) + Real.log n * pull f a := by
    ext a
    have h : Real.exp (a/4) * Real.exp (-a/4) = 1 := by
      rw [← Real.exp_add, show a/4+-a/4=0 by ring, Real.exp_zero]
    unfold untwist smooth pull delay
    linear_combination (f (-a/2) * (t-a)/2) * h
  have h1 : Continuous (fun a => pull f a * ((t-delay n-a)/2)) :=
    (pull_cont hf).mul ((continuous_const.sub continuous_id).div_const 2)
  have h2 : Continuous (fun a => Real.log n * pull f a) :=
    continuous_const.mul (pull_cont hf)
  rw [he, piece_add h1 h2, piece_const_mul, boundary_piece hf]

theorem causal_all (hf : Window f d) (t : ℝ) :
    (∫ a in Icc 0 t, density f a * source (t-a)) =
      ∫ a in Icc 0 t, smooth f a * ((t-a) * source (t-a)) := by
  have hk : Continuous (fun a => smooth f a * (t-a)) :=
    (smooth_cont hf.cont).mul (continuous_const.sub continuous_id)
  have he : (fun a => smooth f a * ((t-a) * source (t-a))) =
      fun a => (smooth f a * (t-a)) * source (t-a) :=
    funext fun _ => (mul_assoc _ _ _).symm
  rw [he, source_kernel hk, source_kernel (density_continuous hf), density_decompose]
  congr 1
  simp_rw [piece_add (boundary_cont hf.cont) (stream_cont hf), smooth_piece hf.cont]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  rw [← common_divisors (piece (pull f))]
  exact Finset.sum_congr rfl fun n hn => stream_piece hf (sub_nonneg.mpr (mem_terms.mp hn).2)

theorem causal (hf : Window f d) : CausalIdentity f source :=
  fun t _ => causal_all hf t

/-- The real single-window arithmetic input alone controls the local total variation
of the smoothed logarithmic derivative. -/
theorem prime_to_variation (hf : Window f d) {Y C : ℝ} (hp : PrimeUpper f Y C) :
    UnitVariation (density f) :=
  source_variation hf hp (causal hf)

#print axioms HPGen.Bound.causal
#print axioms HPGen.Bound.prime_to_variation

end HPGen.Bound
