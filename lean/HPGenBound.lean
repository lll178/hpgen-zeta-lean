import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open MeasureTheory Real Set ArithmeticFunction
namespace HPGen
namespace Bound


/-- Positivity of the convolution tested at the far end of a unit segment bounds
the absolute variation on that segment using only an upper bound for the density. -/
theorem variation_of_convolution {q b : ℝ → ℝ} {m L : ℝ}
    (hq : Integrable q) (hq0 : ∀ x, 0 ≤ q x)
    (hm : 0 < m) (hq1 : ∀ x ∈ Icc (0 : ℝ) 1, m ≤ q x)
    (hb : ContinuousOn b (Ici 0)) (hL : 0 ≤ L) (hbL : ∀ x, 0 ≤ x → b x ≤ L)
    (hconv : ∀ t : ℝ, 1 ≤ t → 0 ≤ ∫ a in Icc 0 t, b a * q (t - a))
    {r : ℝ} (hr : 0 ≤ r) :
    (∫ a in Icc r (r + 1), |b a|) ≤ L + L * (∫ u, q u) / m := by
  let t := r + 1
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have hsub : Icc r t ⊆ Icc (0 : ℝ) t := Icc_subset_Icc_left hr
  have hbc : ContinuousOn b (Icc 0 t) := hb.mono Icc_subset_Ici_self
  have hq' : Integrable (fun x => q (t-x)) := hq.comp_sub_left t
  have hqi : IntegrableOn (fun x => q (t-x)) (Icc 0 t) := hq'.integrableOn
  have hbi : IntegrableOn (fun x => b x * q (t-x)) (Icc 0 t) := by
    simpa only [mul_comm] using hqi.mul_continuousOn hbc isCompact_Icc
  let g : ℝ → ℝ := fun a => L * q (t-a) - b a * q (t-a)
  have hgi : IntegrableOn g (Icc 0 t) := (hqi.const_mul L).sub hbi
  have hg : 0 ≤ᵐ[volume.restrict (Icc 0 t)] g :=
    ae_restrict_of_forall_mem measurableSet_Icc fun a ha =>
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hbL a ha.1) (hq0 _))
  have hsmall : (∫ a in Icc r t, g a) ≤ L * (∫ u, q u) := by
    calc
      _ ≤ ∫ a in Icc 0 t, g a :=
        setIntegral_mono_set hgi hg (Filter.Eventually.of_forall hsub)
      _ = L * (∫ a in Icc 0 t, q (t-a)) - ∫ a in Icc 0 t, b a * q (t-a) := by
        dsimp only [g]
        rw [integral_sub (hqi.const_mul L) hbi, integral_const_mul]
      _ ≤ L * (∫ a : ℝ, q (t-a)) := by
        refine (sub_le_self _ (hconv t ht)).trans (mul_le_mul_of_nonneg_left ?_ hL)
        exact setIntegral_le_integral hq' (Filter.Eventually.of_forall fun a => hq0 _)
      _ = _ := by rw [integral_sub_left_eq_self q volume t]
  have hab : IntegrableOn (fun a => |b a|) (Icc r t) :=
    (hbc.mono hsub).abs.integrableOn_compact isCompact_Icc
  have hconst : IntegrableOn (fun _ : ℝ => L) (Icc r t) := continuous_const.integrableOn_Icc
  have htest : (∫ a in Icc r t, m * (|b a| - L)) ≤ ∫ a in Icc r t, g a := by
    refine setIntegral_mono_on ((hab.sub hconst).const_mul m) (hgi.mono_set hsub)
      measurableSet_Icc ?_
    intro a ha
    have hlow := hq1 (t-a) ⟨sub_nonneg.mpr ha.2, by dsimp [t]; linarith [ha.1]⟩
    have htop := hbL a (hr.trans ha.1)
    have hb' : |b a| - L ≤ L - b a := by
      rw [abs_eq_max_neg]
      rcases le_total (b a) (-b a) with h|h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    exact (mul_le_mul_of_nonneg_left hb' hm.le).trans
      ((mul_le_mul_of_nonneg_right hlow (sub_nonneg.mpr htop)).trans_eq
        (by dsimp [g]; ring))
  have h := htest.trans hsmall
  rw [integral_const_mul, integral_sub hab hconst, setIntegral_const,
    Real.volume_real_Icc, show t-r=1 by dsimp [t]; ring, max_eq_left zero_le_one,
    one_smul, mul_comm] at h
  exact (sub_le_iff_le_add'.mp ((le_div_iff₀ hm).mpr h))


/-- The translated window vanishes to the right of zero. This makes the floor
in the following sums an exact cutoff, not an approximation. -/
structure Window (f : ℝ → ℝ) (d : ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  supp : ∀ x ∉ Icc (-d) 0, f x = 0

def primeSum (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊Real.exp y⌋₊ with n.Prime, Real.log n * f (Real.log n - y)

def powerSum (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊Real.exp y⌋₊, vonMangoldt n * f (Real.log n - y)

def mass (f : ℝ → ℝ) : ℝ := ∫ v : ℝ, Real.exp v * f v

/-- The real-line upper bound needed from arithmetic, after averaging and shifting. -/
def PrimeUpper (f : ℝ → ℝ) (Y C : ℝ) : Prop :=
  ∀ y : ℝ, Y ≤ y → primeSum f y ≤ Real.exp y * mass f + C * Real.exp (y/2)

variable {f : ℝ → ℝ} {d Y C : ℝ}

theorem Window.bdd (hf : Window f d) : ∃ M : ℝ, 0 ≤ M ∧ ∀ v, f v ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -d) (b := 0)).bddAbove_image hf.cont.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun v => ?_⟩
  by_cases hv : v ∈ Icc (-d) 0
  · exact le_max_of_le_right (hM ⟨v,hv,rfl⟩)
  · rw [hf.supp v hv]
    exact le_max_left _ _


/-- Prime powers cost at most a constant times the square-root scale. -/
theorem power_upper (hf : Window f d) (hp : PrimeUpper f Y C) :
    ∃ C' : ℝ, ∀ y : ℝ, Y ≤ y →
      powerSum f y ≤ Real.exp y * mass f + C' * Real.exp (y/2) := by
  obtain ⟨M,hM,hfM⟩ := hf.bdd
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C + K*M, fun y hy => ?_⟩
  let s := Finset.Ioc 0 ⌊Real.exp y⌋₊
  let w : ℕ → ℝ := fun n => vonMangoldt n * f (Real.log n - y)
  have hmain : (∑ n ∈ s with n.Prime, w n) = primeSum f y := by
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp [w]
    rw [vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2]
  have hsqrt : √(Real.exp y) = Real.exp (y/2) := by
    have ht : Real.exp (y/2) ^ 2 = Real.exp y := by
      rw [sq, ← Real.exp_add, show y/2+y/2=y by ring]
    exact ht ▸ Real.sqrt_sq (Real.exp_pos (y/2)).le
  have hrest : (∑ n ∈ s with ¬n.Prime, w n) ≤ K * Real.exp (y/2) * M := by
    calc
      _ ≤ ∑ n ∈ s with ¬n.Prime, vonMangoldt n * M :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hfM _) vonMangoldt_nonneg
      _ = (Chebyshev.psi (Real.exp y) - Chebyshev.theta (Real.exp y)) * M := by
        rw [← Finset.sum_mul, Chebyshev.psi_sub_theta_eq_sum_not_prime]
      _ ≤ _ := by
        rw [← hsqrt]
        exact mul_le_mul_of_nonneg_right (hK _) hM
  change (∑ n ∈ s, w n) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s Nat.Prime w, hmain]
  exact (add_le_add (hp y hy) hrest).trans_eq (by ring)

theorem power_continuous (hf : Window f d) : Continuous (powerSum f) := by
  rw [continuous_iff_continuousAt]
  intro y
  let s := Finset.Ioc 0 ⌊Real.exp (y+1)⌋₊
  have h : Continuous (fun u : ℝ => ∑ n ∈ s, vonMangoldt n * f (Real.log n - u)) :=
    continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (hf.cont.comp (continuous_const.sub continuous_id))
  apply h.continuousAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (show y < y+1 by linarith)] with u hu
  refine Finset.sum_subset ?_ ?_
  · exact Finset.Ioc_subset_Ioc le_rfl (Nat.floor_mono (Real.exp_le_exp.mpr hu.le))
  · intro n hn hn'
    have hn0 := (Finset.mem_Ioc.mp hn).1
    have hx : Real.exp u < n :=
      lt_of_not_ge fun hx => hn' (Finset.mem_Ioc.mpr ⟨hn0,Nat.le_floor hx⟩)
    have hnR : (0 : ℝ) < n := lt_trans (Real.exp_pos u) hx
    have hu' : u < Real.log n := (Real.lt_log_iff_exp_lt hnR).mpr hx
    rw [hf.supp _ (fun hz => not_le.mpr (sub_pos.mpr hu') hz.2), mul_zero]


/-- The two boundary primitives use the same moving lower endpoint. -/
def band (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ v in (-t/2)..0, g v

def density (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-t/4) * (2 * band f t + powerSum f (t/2))
  - Real.exp (t/4) * band (fun v => Real.exp v * f v) t

theorem band_continuous {g : ℝ → ℝ} (hg : Continuous g) : Continuous (band g) := by
  have h := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => hg.intervalIntegrable a b) 0
  have he : band g = fun t => -(∫ v in (0 : ℝ)..(-t/2), g v) :=
    funext fun _ => intervalIntegral.integral_symm _ _
  rw [he]
  exact (h.comp (continuous_id.neg.div_const 2)).neg

theorem density_continuous (hf : Window f d) : Continuous (density f) :=
  (Real.continuous_exp.comp (continuous_id.neg.div_const 4) |>.mul
    ((continuous_const.mul (band_continuous hf.cont)).add
        ((power_continuous hf).comp (continuous_id.div_const 2)))).sub
  ((Real.continuous_exp.comp (continuous_id.div_const 4)).mul
    (band_continuous (Real.continuous_exp.mul hf.cont)))

theorem band_full {g : ℝ → ℝ} (hg : ∀ x ∉ Icc (-d) 0, g x = 0)
    {t : ℝ} (ht : 0 ≤ t) (hd : d ≤ t / 2) :
    band g t = ∫ v, g v := by
  unfold band
  rw [intervalIntegral.integral_of_le (by linarith : -t/2 ≤ 0),
    ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hg x (fun h => hx (Icc_subset_Icc_left (by linarith : -t/2 ≤ -d) h)))


/-- The main term in the prime sum cancels the increasing boundary exponential.
Constants for the compact initial segment can depend on the whole window. -/
theorem density_upper (hf : Window f d) (hp : PrimeUpper f Y C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 ≤ t → density f t ≤ L := by
  obtain ⟨J,hJ⟩ := power_upper hf hp
  let T := 2 * max d Y
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image
    (density_continuous hf).continuousOn
  refine ⟨max 0 (max K (2 * (∫ x, f x) + J)), le_max_left _ _, fun t ht => ?_⟩
  apply le_max_of_le_right
  rcases le_total t T with ht'|ht'
  · exact le_max_of_le_left (hK ⟨t, ⟨ht, ht'⟩, rfl⟩)
  apply le_max_of_le_right
  have hb : max d Y ≤ t/2 := by dsimp [T] at ht'; linarith
  have hd := (le_max_left d Y).trans hb
  have hy := (le_max_right d Y).trans hb
  have hu := hJ (t/2) hy
  have h1 : Real.exp (-t/4) * Real.exp (t/2) = Real.exp (t/4) := by
    rw [← Real.exp_add, show -t/4+t/2=t/4 by ring]
  have h2 : Real.exp (-t/4) * Real.exp (t/2/2) = 1 := by
    rw [← Real.exp_add, show -t/4+t/2/2=0 by ring,Real.exp_zero]
  have h3 : band (fun v => Real.exp v * f v) t = mass f :=
    band_full (fun v hv => by rw [hf.supp v hv, mul_zero]) ht hd
  have h4 : Real.exp (-t/4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold density
  rw [band_full hf.supp ht hd, h3]
  simp only [mul_add]
  have hu' := mul_le_mul_of_nonneg_left hu (Real.exp_pos (-t/4)).le
  rw [mul_add, ← mul_assoc, h1, mul_left_comm _ J, h2, mul_one] at hu'
  have hi : 0 ≤ 2 * (∫ v, f v) := mul_nonneg (by norm_num) (integral_nonneg hf.nonneg)
  linarith [mul_le_of_le_one_left hi h4]

/-- The time-side smoothing probability density on the causal half-axis. -/
def smooth (f : ℝ → ℝ) (a : ℝ) := (1/2 : ℝ) * Real.exp (-a/4) * f (-a/2)

/-- This is the exact causal convolution identity needed from the arithmetic source.
Only the range t ≥ 1 is needed for unit segments. -/
def CausalIdentity (f q : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t →
    (∫ a in Icc 0 t, density f a * q (t-a)) =
      ∫ a in Icc 0 t, smooth f a * ((t-a) * q (t-a))

def UnitVariation (b : ℝ → ℝ) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ r : ℝ, 0 ≤ r → (∫ a in Icc r (r+1), |b a|) ≤ L

/-- From the real prime window and the causal identity to uniform variation. -/
theorem unitVariation {q : ℝ → ℝ} {m : ℝ}
    (hf : Window f d) (hp : PrimeUpper f Y C)
    (hq : Integrable q) (hq0 : ∀ x, 0 ≤ q x)
    (hm : 0 < m) (hq1 : ∀ x ∈ Icc (0 : ℝ) 1, m ≤ q x)
    (he : CausalIdentity f q) : UnitVariation (density f) := by
  obtain ⟨L,hL,hbL⟩ := density_upper hf hp
  refine ⟨L + L * (∫ u, q u) / m,
    add_nonneg hL (div_nonneg (mul_nonneg hL (integral_nonneg hq0)) hm.le), fun _ hr => ?_⟩
  refine variation_of_convolution hq hq0 hm hq1 (density_continuous hf).continuousOn
    hL hbL ?_ hr
  intro t ht
  rw [he t ht]
  refine setIntegral_nonneg measurableSet_Icc fun a ha => ?_
  exact mul_nonneg (mul_nonneg (by positivity) (hf.nonneg _))
    (mul_nonneg (sub_nonneg.mpr ha.2) (hq0 _))

#print axioms HPGen.Bound.unitVariation

/-- The integer counting source, extended by zero to negative times. -/
def logTotal (N : ℕ) : ℝ := ∑ n ∈ Finset.Ioc 0 N, Real.log n

def source (t : ℝ) : ℝ :=
  if 0 ≤ t then
    let N := ⌊Real.exp (t/2)⌋₊
    (1/2 : ℝ) * Real.exp (-t/4) * (N * (1-t/2) + logTotal N)
  else 0

lemma log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (Real.log y - Real.log x) ≤ y - x := by
  rw [← Real.log_div hy.ne' hx.ne']
  calc
    _ ≤ x * (y/x - 1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    _ = y - x := by rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]


theorem source_as_sum {t : ℝ} (ht : 0 ≤ t) :
    source t = (1/2 : ℝ) * Real.exp (-t/4) *
      ∑ n ∈ Finset.Ioc 0 ⌊Real.exp (t/2)⌋₊, (1 - t/2 + Real.log n) := by
  simp [source, ht, Finset.sum_add_distrib, logTotal, mul_sub]

lemma count_bounds {N : ℕ} (hN : 1 ≤ N) :
    1 ≤ N * (1 - Real.log N) + logTotal N ∧
      N * (1 - Real.log N) + logTotal N ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp [logTotal]
  | succ n hn ih =>
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hy : 0 < (n : ℝ) := by linarith
    have hz : 0 < (n : ℝ) + 1 := by linarith
    have hrec : logTotal (n + 1) = logTotal n + Real.log (↑(n + 1 : ℕ)) :=
      Finset.sum_Ioc_succ_top (Nat.zero_le n) _
    rw [hrec, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith [ih.1,log_tangent hy hz], by linarith [ih.2,log_tangent hz hy]⟩

theorem source_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 < source t ∧ source t ≤ (1/2 : ℝ) * Real.exp (-t/4) * (1 + t/2) := by
  let N := ⌊Real.exp (t/2)⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr (by linarith))
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy : 0 < (N : ℝ) := by linarith
  have hlt : Real.exp (t/2) < N + (1 : ℝ) := Nat.lt_floor_add_one _
  have hle : (N : ℝ) ≤ Real.exp (t/2) := Nat.floor_le (Real.exp_pos _).le
  have hc := count_bounds hN
  have hr := log_tangent hy (Real.exp_pos (t/2))
  have hl := Real.log_le_log hy hle
  rw [Real.log_exp] at hr hl
  have h1 : 0 < N * (1 - t/2) + logTotal N := by linarith [hc.1]
  have h2 : N * (1 - t/2) + logTotal N ≤ 1 + t/2 := by
    linarith [hc.2, mul_le_mul_of_nonneg_left hl hy.le]
  rw [source, ite_eq_left ht]
  exact ⟨mul_pos (by positivity) h1, mul_le_mul_of_nonneg_left h2 (by positivity)⟩

theorem source_nonneg (t : ℝ) : 0 ≤ source t := by
  by_cases ht : 0 ≤ t
  · exact (source_bounds ht).1.le
  · simp [source, ht]

theorem source_first (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Real.exp (-1/4) / 4 ≤ source t := by
  let N := ⌊Real.exp (t/2)⌋₊
  have hN : 1 ≤ N := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp_iff.mpr (by linarith [ht.1]))
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum : 0 ≤ logTotal N := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hb : (1 : ℝ)/2 ≤ N * (1-t/2) + logTotal N := by
    have h1 : (1 : ℝ)/2 ≤ 1-t/2 := by linarith [ht.2]
    linarith [mul_le_mul hx h1 (by norm_num) (Nat.cast_nonneg N)]
  have he := Real.exp_le_exp.mpr (show (-1 : ℝ)/4 ≤ -t/4 by linarith [ht.2])
  rw [source, ite_eq_left ht.1]
  exact (show Real.exp (-1/4) / 4 = 1/2 * Real.exp (-1/4) * (1/2) by ring).le.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) hb (by norm_num) (by positivity))

theorem source_measurable : Measurable source := by
  have hN : Measurable (fun t : ℝ => ⌊Real.exp (t/2)⌋₊) :=
    (Real.measurable_exp.comp (measurable_id.div_const 2)).nat_floor
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    ((measurable_const.mul (Real.measurable_exp.comp (measurable_id.neg.div_const 4))).mul
      (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hN |>.mul
        (measurable_const.sub (measurable_id.div_const 2))).add
          ((measurable_of_countable logTotal).comp hN))) measurable_const

theorem source_exp_tail {t : ℝ} (ht : 0 ≤ t) :
    source t ≤ 2 * Real.exp ((-1/8) * t) := by
  have hc : 1+t/2 ≤ 4 * Real.exp (t/8) := by linarith [Real.add_one_le_exp (t/8)]
  refine (source_bounds ht).2.trans
    ((mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1/2 * Real.exp (-t/4))).trans_eq ?_)
  rw [show (1/2 : ℝ) * Real.exp (-t/4) * (4 * Real.exp (t/8)) =
    2 * (Real.exp (-t/4) * Real.exp (t/8)) by ring, ← Real.exp_add,
    show -t/4 + t/8 = -1/8*t by ring]

theorem source_integrable : Integrable source := by
  have hs : Function.support source ⊆ Ici 0 := by
    intro x hx
    change 0 ≤ x
    exact le_of_not_gt fun h => hx (by simp [source, not_le.mpr h])
  rw [← integrableOn_iff_integrable_of_support_subset hs]
  have he : IntegrableOn (fun x : ℝ => Real.exp ((-1/8) * x)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (by norm_num) 0)
  exact (he.const_mul 2).mono' source_measurable.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ici fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (source_nonneg _)]
      exact source_exp_tail ht)

/-- Only the smoothing identity remains on the analytic side of this bound.
The source, its sign and integrability, and the compact initial segment are explicit. -/
theorem source_variation (hf : Window f d) (hp : PrimeUpper f Y C)
    (he : CausalIdentity f source) : UnitVariation (density f) :=
  unitVariation hf hp source_integrable source_nonneg (by positivity) source_first he

#print axioms HPGen.Bound.source_variation

end Bound
end HPGen
