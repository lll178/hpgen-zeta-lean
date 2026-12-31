import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open Complex Filter Topology
namespace HPGen.Layers

/-- Count all threshold layers k ≥ 1 with mass ≥ k / t². -/
def count (t mass : ℝ) : ℕ := ⌊mass * t^2⌋₊

theorem threshold {t mass : ℝ} (ht : 0 < t) (k : ℕ) :
    k < count t mass ↔ ((↑(k+1) : ℝ) / t^2 ≤ mass) := by
  rw [count, Nat.lt_iff_add_one_le, Nat.le_floor_iff' (Nat.succ_ne_zero _),
    div_le_iff₀ (by positivity)]

theorem recover {t mass : ℝ} {n : ℕ} (ht : 0 < t) (hm : mass = n / t^2) :
    count t mass = n := by
  rw [count, hm, div_mul_cancel₀ _ (by positivity), Nat.floor_natCast]

/-- The quadratic remainder makes regularization unconditionally summable,
before any grouping into opposite frequencies. -/
def reg (u : ℂ) : ℂ := (1 - u) * exp u

theorem reg_bound {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖reg u - 1‖ ≤ 3 * ‖u‖^2 := by
  rw [show reg u - 1 = (exp u - 1 - u) - u * (exp u - 1) by unfold reg; ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have hb := mul_le_mul_of_nonneg_left (norm_exp_sub_one_le hu) (norm_nonneg u)
  linarith [norm_exp_sub_one_sub_id_le hu]

theorem reg_pair (u : ℂ) : reg u * reg (-u) = 1 - u^2 := by
  unfold reg
  rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero]
  ring

theorem reg_product {β : Type*} {u : β → ℂ} (hs : Summable (fun i => ‖u i‖^2)) :
    Multipliable (fun i => reg (u i)) := by
  have h : Summable (fun i => ‖reg (u i) - 1‖) := by
    apply (hs.mul_left 3).of_norm_bounded_eventually
    filter_upwards [hs.tendsto_cofinite_zero.eventually_le_const zero_lt_one] with i hi
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact reg_bound (by nlinarith [norm_nonneg (u i)])
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable h

variable {ι : Type*} (t w : ι → ℝ)

/-- Each positive frequency has a finite fibre consisting of both signs and
every occupied layer. Its cardinality is chosen without an order oracle. -/
abbrev Fibre (i : ι) := Fin (count (t i) (w i)) × Bool
abbrev Slots := Σ i : ι, Fibre t w i

def invFreq (p : Slots t w) : ℂ :=
  if p.2.2 then (t p.1 : ℂ)⁻¹ else -(t p.1 : ℂ)⁻¹

def det₂ (z : ℂ) := ∏' p : Slots t w, reg (z * invFreq t w p)

variable {t w} {n : ι → ℕ}

theorem fibre_mass (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (i : ι) : (∑' p : Fibre t w i, ‖invFreq t w ⟨i,p⟩‖^2) = 2 * w i := by
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp only [invFreq, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    norm_neg, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos (ht i),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, recover (ht i) (hw i)]
  rw [hw]
  ring

theorem hs_mass (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (hs : Summable w) :
    HasSum (fun p : Slots t w => ‖invFreq t w p‖^2) (2 * ∑' i, w i) := by
  have h : Summable (fun p : Slots t w => ‖invFreq t w p‖^2) := by
    refine (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun i => (hasSum_fintype _).summable, ?_⟩
    simp only [fibre_mass ht hw]
    exact hs.mul_left 2
  have he := h.hasSum.sigma (g := fun i => 2 * w i) (fun i => by
    rw [← fibre_mass ht hw i, tsum_fintype]
    exact hasSum_fintype _)
  rw [← he.unique (hs.hasSum.mul_left 2)]
  exact h.hasSum

theorem fibre_product (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (z : ℂ) (i : ι) :
    (∏ p : Fibre t w i, reg (z * invFreq t w ⟨i,p⟩)) =
      (1 - z^2/(t i : ℂ)^2)^(n i) := by
  rw [Fintype.prod_prod_type]
  simp only [invFreq, Fintype.prod_bool, Bool.false_eq_true, ↓reduceIte, mul_neg, reg_pair,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, recover (ht i) (hw i),
    div_eq_mul_inv, mul_pow, inv_pow]

theorem determinant (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (hs : Summable w) (z : ℂ) :
    HasProd (fun i => (1 - z^2/(t i : ℂ)^2)^(n i)) (det₂ t w z) := by
  have h : Summable (fun p : Slots t w => ‖z * invFreq t w p‖^2) := by
    simp only [norm_mul, mul_pow]
    exact (hs_mass ht hw hs).summable.mul_left _
  refine (reg_product h).hasProd.sigma fun i => ?_
  rw [← fibre_product ht hw z i]
  exact hasProd_fintype _

#print axioms HPGen.Layers.threshold
#print axioms HPGen.Layers.hs_mass
#print axioms HPGen.Layers.determinant

/-- One slot per positive signed pair. -/
abbrev Pairs (t w : ι → ℝ) := Σ i : ι, Fin (count (t i) (w i))
def term (t w : ι → ℝ) (p : Pairs t w) (z : ℂ) := 1 + z^2/(t p.1 : ℂ)^2
def D (t w : ι → ℝ) (z : ℂ) := ∏' p : Pairs t w, term t w p z

theorem major (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (hs : Summable w) :
    Summable (fun p : Pairs t w => 1 / (t p.1)^2) := by
  refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr
    ⟨fun i => (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, recover (ht _) (hw _), nsmul_eq_mul, mul_one_div]
  simpa only [← hw] using hs

theorem local_product (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (hs : Summable w) :
    HasProdLocallyUniformlyOn (term t w) (D t w) Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨r,hr⟩ := hK.isBounded.exists_norm_le
  apply Summable.hasProdUniformlyOn_one_add (f := fun p : Pairs t w =>
    fun z : ℂ => z^2/(t p.1 : ℂ)^2) hK ((major ht hw hs).mul_left (r^2))
  · filter_upwards with p z hz
    simp only [norm_div, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, mul_one_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) (hr z hz) 2)
      (sq_nonneg _)
  · fun_prop

theorem entire (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (hs : Summable w) : Differentiable ℂ (D t w) := by
  have h : TendstoLocallyUniformlyOn
      (fun s : Finset (Pairs t w) => fun z => ∏ i ∈ s, term t w i z) (D t w) atTop Set.univ :=
    local_product ht hw hs
  apply differentiableOn_univ.mp
  apply h.differentiableOn _ isOpen_univ
  filter_upwards with s
  unfold term
  fun_prop

theorem log_term (ht : ∀ i, 0 < t i) (p : Pairs t w) (z : ℂ) :
    logDeriv (term t w p) z = 2 * z / (z^2 + (t p.1 : ℂ)^2) := by
  have ht' : (t p.1 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ht _).ne'
  unfold term
  simp only [logDeriv_apply, deriv_const_add', deriv_div_const,
    differentiableAt_fun_id, deriv_fun_pow, Nat.cast_ofNat, deriv_id'']
  rw [show (1 + z^2/(t p.1 : ℂ)^2) = (z^2 + (t p.1 : ℂ)^2)/(t p.1 : ℂ)^2 by field_simp; ring]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ ht')]
  norm_num

theorem log_product (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (hs : Summable w) (z : ℂ) (hz : D t w z ≠ 0) :
    HasSum (fun i => (n i : ℂ) * (2*z / (z^2 + (t i : ℂ)^2))) (logDeriv (D t w) z) := by
  have hne (p : Pairs t w) : term t w p z ≠ 0 := by
    intro hp
    exact hz (tprod_of_exists_eq_zero (f := fun p => term t w p z) ⟨p,hp⟩)
  have hlog : HasSum (fun p : Pairs t w => logDeriv (term t w p) z)
      (logDeriv (D t w) z) := by
    refine logDeriv_tendsto isOpen_univ (Set.mem_univ z)
      (local_product ht hw hs) (.of_forall (fun s => by unfold term; fun_prop)) hz
      |>.congr fun b => ?_
    rw [logDeriv_fun_prod (fun i _ => hne i) (fun i _ => by unfold term; fun_prop)]
  refine hlog.sigma (fun i => ?_)
  simpa only [log_term ht, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, recover (ht i) (hw i), nsmul_eq_mul] using
    hasSum_fintype (fun j : Fin (count (t i) (w i)) => logDeriv (term t w ⟨i,j⟩) z)

theorem rotate (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (hs : Summable w) (z : ℂ) : D t w (I*z) = det₂ t w z := by
  refine HasProd.unique ?_ (determinant ht hw hs z)
  refine ((local_product ht hw hs).hasProd (Set.mem_univ (I*z))).sigma fun i => ?_
  simpa only [term, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    recover (ht i) (hw i), mul_pow, I_sq, neg_one_mul, neg_div, ← sub_eq_add_neg] using
    hasProd_fintype (fun j : Fin (count (t i) (w i)) => term t w ⟨i,j⟩ (I*z))

#print axioms HPGen.Layers.log_product
#print axioms HPGen.Layers.rotate

/-- Identify the global determinant from the *local* first logarithmic derivative.
The product, its normalisation and its analytic continuation are conclusions. -/
theorem identify (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (hs : Summable w) {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0)
    (hm : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun i => (n i : ℂ) * (2*z / (z^2 + (t i : ℂ)^2))) (logDeriv F z)) (z : ℂ) :
    det₂ t w z = F (I*z) / F 0 := by
  have hd := entire ht hw hs
  have hD : D t w 0 = 1 := by simp [D,term]
  have hD' : D t w 0 ≠ 0 := hD ▸ one_ne_zero
  have he := (hm.and ((hd.continuous.continuousAt.eventually_ne hD').and
    (hF.continuous.continuousAt.eventually_ne h0)))
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp he
  have hh (x : ℂ) (hx : x ∈ Metric.ball (0:ℂ) r) := hb (y := x) hx
  obtain ⟨c,_,hc⟩ := (logDeriv_eqOn_iff hF.differentiableOn hd.differentiableOn
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun x hx => (hh x hx).2.1) (fun x hx => (hh x hx).2.2)).mp
    (fun x hx => (hh x hx).1.unique (log_product ht hw hs x (hh x hx).2.1))
  have hz := hc (Metric.mem_ball_self hr)
  simp only [Pi.smul_apply, smul_eq_mul, hD, mul_one] at hz
  have hhD : Differentiable ℂ (c • D t w) := by
    exact hd.const_smul c
  have hid := (hF.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (hhD.differentiableOn.analyticOnNhd isOpen_univ) (hc.eventuallyEq_of_mem (Metric.ball_mem_nhds _ hr))
  rw [← rotate ht hw hs, eq_div_iff h0, congrFun hid (I*z)]
  simp only [Pi.smul_apply, smul_eq_mul, hz, mul_comm]

#print axioms HPGen.Layers.identify

/-- Read the pair of atoms of masses w at ±t in the scalar resolvent. -/
def pairEntry (t w : ℝ) (z : ℂ) : ℂ :=
  (w : ℂ) * ((z - I * t)⁻¹ + (z + I * t)⁻¹)

theorem atom_identity {a b : ℝ} {k : ℕ} {z : ℂ} (ha : 0 < a) (hb : b = k / a^2)
    (hp : k ≠ 0 → z^2 + (a:ℂ)^2 ≠ 0) :
    2*z*(b:ℂ) - z^2 * pairEntry a b z =
      (k : ℂ) * (2*z / (z^2 + (a : ℂ)^2)) := by
  by_cases hk : k = 0
  · simp [pairEntry,hb,hk]
  have ha' : (a:ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hpair : (z - I * a) * (z + I * a) = z^2 + (a : ℂ)^2 := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, I_sq]; ring
  have hprod : (z - I * a) * (z + I * a) ≠ 0 := hpair ▸ hp hk
  obtain ⟨hm,hp'⟩ := mul_ne_zero_iff.mp hprod
  have hq : (z - I * a)⁻¹ + (z + I * a)⁻¹ = 2*z/(z^2 + (a:ℂ)^2) := by
    rw [← hpair]; field_simp; ring
  unfold pairEntry
  rw [hb, hq, ofReal_div, ofReal_pow, ofReal_natCast]
  have ht := hp hk
  field_simp
  ring

/-- The resolvent is only needed on a neighbourhood of the origin.
No enumeration of the zeros of F, product expansion, or nonvanishing
outside this neighbourhood is an input. -/
theorem from_resolvent (ht : ∀ i, 0 < t i) (hw : ∀ i, w i = n i / (t i)^2)
    (hs : Summable w) {F R : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 ≠ 0)
    (hr : ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun i => pairEntry (t i) (w i) z) (R z))
    (hread : ∀ᶠ z in 𝓝 (0 : ℂ),
      deriv F z = (2*z*Complex.ofReal (∑' i, w i) - z^2 * R z) * F z) (z : ℂ) :
    det₂ t w z = F (I*z) / F 0 := by
  refine identify ht hw hs hF h0 ?_ z
  have hd := entire ht hw hs
  have hD : D t w 0 ≠ 0 := by simp [D,term]
  filter_upwards [hr, hread, hd.continuous.continuousAt.eventually_ne hD,
    hF.continuous.continuousAt.eventually_ne h0] with x hx hrd hDx hFx
  rw [logDeriv_apply, hrd, mul_div_cancel_right₀ _ hFx]
  have hdif := ((Complex.hasSum_ofReal.mpr hs.hasSum).mul_left (2*x)).sub (hx.mul_left (x^2))
  refine hdif.congr_fun (fun i => ?_)
  symm
  apply atom_identity (ht i) (hw i)
  intro hk he
  have hk' : 0 < count (t i) (w i) := by
    rw [recover (ht i) (hw i)]
    exact Nat.pos_of_ne_zero hk
  let p : Pairs t w := ⟨i,⟨0,hk'⟩⟩
  apply hDx
  refine tprod_of_exists_eq_zero (f := fun p => term t w p x) ⟨p, ?_⟩
  change 1 + x^2 / (t i : ℂ)^2 = 0
  rw [eq_neg_of_add_eq_zero_left he, neg_div, div_self (pow_ne_zero _ (ofReal_ne_zero.mpr (ht i).ne'))]
  ring

#print axioms HPGen.Layers.from_resolvent
end HPGen.Layers
