import HPGenChain
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
Construct mixed jets at every real pair directly from the entire centered ξ.
The coefficients of the reflected divided difference of F are (-1)^j a_(i+j+1).
Their two shifted tails cancel exactly, including across the reflection diagonal.
Absolute convergence on each square controls both individual tails and the
simultaneous square truncations required by HPGen.Jets.
-/
open Filter Complex Set
open scoped Topology
noncomputable section
namespace HPGen.Series


/-- The coefficients of a globally convergent bivariate power series.
The estimate need hold only on radii at least one. -/
def Entire (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ i j, |c i j| * R^(i+j) ≤ M

def term (c : ℕ → ℕ → ℝ) (a b : ℕ) (x y : ℝ) (p : ℕ × ℕ) : ℝ :=
  x^p.1 * y^p.2 * c (a+p.1) (b+p.2)

def K (c : ℕ → ℕ → ℝ) (a b : ℕ) (x y : ℝ) : ℝ :=
  ∑' p, term c a b x y p

variable {c : ℕ → ℕ → ℝ}

theorem Entire.major (hc : Entire c) (a b : ℕ) (R : ℝ) (hr : 1 ≤ R) :
    ∃ g : ℕ × ℕ → ℝ, Summable g ∧
      ∀ x y : ℝ, |x| ≤ R → |y| ≤ R → ∀ p, ‖term c a b x y p‖ ≤ g p := by
  obtain ⟨M,hM,hc'⟩ := hc (2*R) (by linarith)
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h0 : (0:ℝ) ≤ R := by linarith
  refine ⟨fun p => M * ((1/2:ℝ)^p.1 * (1/2:ℝ)^p.2),
    (hg.mul_of_nonneg hg (fun _ => by dsimp; positivity)
      (fun _ => by dsimp; positivity)).mul_left M, ?_⟩
  intro x y hx hy p
  rcases p with ⟨i,j⟩
  have he : |c (a+i) (b+j)| * (2*R)^(i+j) ≤ M := by
    refine le_trans ?_ (hc' (a+i) (b+j))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by omega)) (abs_nonneg _)
  simp only [term, Real.norm_eq_abs, abs_mul, abs_pow]
  calc
    _ ≤ R^i * R^j * |c (a+i) (b+j)| := by gcongr
    _ = (|c (a+i) (b+j)| * (2*R)^(i+j)) * ((1/2:ℝ)^i * (1/2:ℝ)^j) := by
      rw [← pow_add, ← pow_add, mul_assoc, ← mul_pow,
        show (2*R) * (1/2) = R by ring, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

theorem Entire.sum (hc : Entire c) (a b : ℕ) (x y : ℝ) :
    Summable (term c a b x y) := by
  obtain ⟨g,hg,he⟩ := hc.major a b (max 1 (max |x| |y|)) (le_max_left _ _)
  apply Summable.of_norm_bounded hg
  exact he x y (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

theorem Entire.cont (hc : Entire c) (a b : ℕ) :
    Continuous (fun p : ℝ × ℝ => K c a b p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let R := 1 + |p.1| + |p.2|
  obtain ⟨g,hg,he⟩ := hc.major a b R (by unfold R; linarith [abs_nonneg p.1, abs_nonneg p.2])
  let U := {q : ℝ × ℝ | |q.1| < R ∧ |q.2| < R}
  have ho : IsOpen U := (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hp : p ∈ U := by
    constructor <;> unfold R <;> linarith [abs_nonneg p.1, abs_nonneg p.2]
  refine ContinuousOn.continuousAt ?_ (ho.mem_nhds hp)
  unfold K
  exact continuousOn_tsum (f := fun n (q : ℝ × ℝ) => term c a b q.1 q.2 n)
    (fun n => by unfold term; fun_prop) hg (fun n q hq => he q.1 q.2 hq.1.le hq.2.le n)

theorem Entire.rect (hc : Entire c) (x y : ℝ) :
    Tendsto (fun N : ℕ => ∑ i : Fin N, ∑ j : Fin N,
      x^i.val * y^j.val * c i.val j.val) atTop (𝓝 (K c 0 0 x y)) := by
  have ht : Tendsto (fun N => (Finset.range N, Finset.range N)) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_finset_range.prodMk tendsto_finset_range
  have h := (hc.sum 0 0 x y).hasSum.comp (tendsto_finsetProd_atTop.comp ht)
  refine h.congr' (.of_forall fun N => ?_)
  simp only [Function.comp_apply, Finset.sum_product, term, zero_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin N, x^i * y^j.val * c i j.val)]
  exact Finset.sum_congr rfl fun i _ =>
    (Fin.sum_univ_eq_sum_range (fun j => x^i * y^j * c i j) N).symm

def flip (c : ℕ → ℕ → ℝ) (i j : ℕ) := c j i

theorem Entire.flip (hc : Entire c) : Entire (Series.flip c) := by
  intro R hR
  obtain ⟨M,hM,h⟩ := hc R hR
  exact ⟨M,hM,fun i j => by rw [add_comm i j]; exact h j i⟩

theorem K_flip (a b : ℕ) (x y : ℝ) :
    K (flip c) a b x y = K c b a y x := by
  unfold K
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (term c b a y x)]
  exact tsum_congr fun ⟨i,j⟩ => by simp only [term, flip, Equiv.prodComm_apply, Prod.swap_prod_mk,
    mul_comm (x^i) (y^j)]

theorem Entire.zero_left (hc : Entire c) (a b : ℕ) (y : ℝ) :
    K c a b 0 y = ∑' j : ℕ, y^j * c a (b+j) := by
  rw [K, (hc.sum _ _ _ _).tsum_prod, tsum_eq_single 0]
  · simp [term]
  · intro i hi
    simp [term, zero_pow hi]

theorem Entire.zero_right (hc : Entire c) (a b : ℕ) (x : ℝ) :
    K c a b x 0 = ∑' i : ℕ, x^i * c (a+i) b := by
  rw [← K_flip, hc.flip.zero_left]
  rfl

theorem Entire.origin (hc : Entire c) (a b : ℕ) : K c a b 0 0 = c a b := by
  rw [hc.zero_left, tsum_eq_single 0]
  · simp
  · intro i hi
    simp [zero_pow hi]

theorem Entire.left (hc : Entire c) (a b : ℕ) (x y : ℝ) :
    x * K c (a+1) b x y = K c a b x y - K c a b 0 y := by
  rw [hc.zero_left, K, K, (hc.sum _ _ _ _).tsum_prod, (hc.sum _ _ _ _).tsum_prod,
    (hc.sum a b x y).prod.tsum_eq_zero_add]
  have h0 : (∑' j, term c a b x y (0,j)) = ∑' j, y^j * c a (b+j) := by simp [term]
  rw [h0, add_sub_cancel_left, ← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [term, show a+1+i = a+(i+1) by omega, pow_succ]
  ring

theorem Entire.right (hc : Entire c) (a b : ℕ) (x y : ℝ) :
    y * K c a (b+1) x y = K c a b x y - K c a b x 0 := by
  simpa only [K_flip] using hc.flip.left b a y x

def Entire.jets (hc : Entire c) : Jets (K c 0 0) where
  K := K c
  base := rfl
  cont := hc.cont
  left := hc.left
  right := hc.right
  series := by
    intro x y
    simp_rw [hc.origin]
    exact hc.rect x y

/-- The full real Taylor expansion is available at every real point. -/
def Expansion (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, HasSum (fun i : ℕ => x^i * a i) (f x)

variable {f : ℝ → ℝ} {a : ℕ → ℝ}

lemma Expansion.norm_sum (ha : Expansion f a) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun i : ℕ => |a i| * R^i) := by
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hR, mul_comm] using
    (ha R).summable.norm

def mulY (a : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j+1), a k * c i (j-k)

theorem Entire.mulY (hc : Entire c) (ha : Expansion f a) : Entire (Series.mulY a c) := by
  intro R hR
  have h0 : 0 ≤ R := by linarith
  obtain ⟨M,hM,hb⟩ := hc R hR
  have hs := ha.norm_sum R h0
  refine ⟨(∑' k, |a k| * R^k) * M,
    mul_nonneg (tsum_nonneg fun _ => by positivity) hM, fun i j => ?_⟩
  calc
    _ ≤ (∑ k ∈ Finset.range (j+1), |a k * c i (j-k)|) * R^(i+j) :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (∑ k ∈ Finset.range (j+1), |a k| * R^k) * M := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkj := Finset.mem_range.mp hk
      rw [abs_mul, show i+j = k+(i+(j-k)) by omega, pow_add]
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hb i (j-k))
        (by positivity : 0 ≤ |a k| * R^k))
    _ ≤ _ := mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ fun _ _ => by positivity) hM

theorem Entire.mulY_eval (hc : Entire c) (ha : Expansion f a) (x y : ℝ) :
    K (Series.mulY a c) 0 0 x y = f y * K c 0 0 x y := by
  rw [K, K, ((hc.mulY ha).sum 0 0 x y).tsum_prod, (hc.sum 0 0 x y).tsum_prod,
    ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← (ha y).tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (ha y).summable.norm ((hc.sum 0 0 x y).prod_factor i).norm]
  refine tsum_congr fun j => ?_
  simp only [term, zero_add, Series.mulY, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkj := Finset.mem_range.mp hk
  have hpow : y^j = y^k * y^(j-k) := by rw [← pow_add, show k+(j-k) = j by omega]
  rw [hpow]
  ring

lemma Entire.add {d : ℕ → ℕ → ℝ} (hc : Entire c) (hd : Entire d) :
    Entire (fun i j => c i j + d i j) := by
  intro R hR
  have h0 : 0 ≤ R := by linarith
  obtain ⟨M,hM,hb⟩ := hc R hR
  obtain ⟨N,hN,hd'⟩ := hd R hR
  refine ⟨M+N,add_nonneg hM hN,fun i j => ?_⟩
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity :
    0 ≤ R^(i+j))).trans ?_
  rw [add_mul]
  exact add_le_add (hb i j) (hd' i j)

lemma Entire.add_eval {d : ℕ → ℕ → ℝ} (hc : Entire c) (hd : Entire d) (x y : ℝ) :
    K (fun i j => c i j + d i j) 0 0 x y = K c 0 0 x y + K d 0 0 x y := by
  rw [K, K, K, ← (hc.sum 0 0 x y).tsum_add (hd.sum 0 0 x y)]
  exact tsum_congr fun _ => mul_add _ _ _

/-- Reflected divided-difference coefficients, including on the diagonal. -/
def divCoeff (a : ℕ → ℝ) (i j : ℕ) := (-1:ℝ)^j * a (i+j+1)

theorem Expansion.divided (ha : Expansion f a) : Entire (divCoeff a) := by
  intro R hR
  have h0 : 0 ≤ R := by linarith
  have hs := ha.norm_sum R h0
  refine ⟨∑' n, |a n| * R^n, tsum_nonneg fun n => by positivity, fun i j => ?_⟩
  simp only [divCoeff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ _))
    (abs_nonneg (a (i+j+1)))).trans (hs.le_tsum _ fun _ _ => by positivity)

lemma Expansion.tail (ha : Expansion f a) (x : ℝ) :
    x * (∑' i, x^i * a (i+1)) = f x - a 0 := by
  rw [← (ha x).tsum_eq, (ha x).summable.tsum_eq_zero_add, pow_zero, one_mul,
    add_sub_cancel_left, ← tsum_mul_left]
  exact tsum_congr fun i => by rw [pow_succ]; ring

lemma div_shift (a : ℕ → ℝ) (x y : ℝ) :
    K (divCoeff a) 0 1 x y = -K (divCoeff a) 1 0 x y := by
  rw [K, K, ← tsum_neg]
  refine tsum_congr fun ⟨i,j⟩ => ?_
  simp only [term, divCoeff, zero_add, show i+(1+j)+1 = 1+i+j+1 by omega,
    pow_add, pow_one]
  ring

theorem Expansion.diff_law (ha : Expansion f a) (x y : ℝ) :
    (x+y) * K (divCoeff a) 0 0 x y = f x - f (-y) := by
  have hc := ha.divided
  have hleft : x * K (divCoeff a) 0 0 x 0 = f x - a 0 := by
    rw [hc.zero_right]
    simpa only [divCoeff, zero_add, add_zero, pow_zero, one_mul] using ha.tail x
  have hright : y * K (divCoeff a) 0 0 0 y = a 0 - f (-y) := by
    rw [hc.zero_left]
    have he : (∑' j, y^j * divCoeff a 0 (0+j)) = ∑' j, (-y)^j * a (j+1) := by
      refine tsum_congr fun j => ?_
      rw [neg_pow]
      simp only [divCoeff, zero_add]
      ring
    rw [he]
    linarith [ha.tail (-y)]
  have hl := hc.left 0 0 x y
  have hr := hc.right 0 0 x y
  rw [div_shift] at hr
  linear_combination -y * hl - x * hr + hleft + hright

/-- Take the real part of an entire Taylor series on the real line. -/
def coefficients (F : ℂ → ℂ) (j : ℕ) : ℝ :=
  (j.factorial : ℝ)⁻¹ * (iteratedDeriv j F 0).re

theorem expansion_of_entire {F : ℂ → ℂ} (h : Differentiable ℂ F) :
    Expansion (fun x : ℝ => (F x).re) (coefficients F) := by
  intro x
  have hs := Complex.hasSum_re (Complex.hasSum_taylorSeries_of_entire h 0 (x:ℂ))
  refine hs.congr_fun fun i => ?_
  rw [smul_eq_mul, smul_eq_mul, sub_zero, ← Complex.ofReal_pow,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  unfold coefficients
  ring

def numerator (a b : ℕ → ℝ) (i j : ℕ) :=
  mulY a (divCoeff b) i j + mulY b (divCoeff a) i j

variable {g : ℝ → ℝ} {b : ℕ → ℝ}

theorem numerator_entire (ha : Expansion f a) (hb : Expansion g b) :
    Entire (numerator a b) :=
  (hb.divided.mulY ha).add (ha.divided.mulY hb)

/-- The coefficient law is valid pointwise even when x+y vanishes. -/
theorem numerator_law (ha : Expansion f a) (hb : Expansion g b)
    (he : ∀ x, f (-x) = f x) (ho : ∀ x, g (-x) = -g x) (x y : ℝ) :
    (x+y) * K (numerator a b) 0 0 x y = g x * f y + g y * f x := by
  have h := (hb.divided.mulY ha).add_eval (ha.divided.mulY hb) x y
  change K (numerator a b) 0 0 x y = _ at h
  rw [h, hb.divided.mulY_eval ha, ha.divided.mulY_eval hb, mul_add,
      mul_left_comm (x+y) (f y), mul_left_comm (x+y) (g y), hb.diff_law,
      ha.diff_law, he, ho]
  ring

lemma xi_deriv (x : ℝ) :
    HasDerivAt centerXiReal (deriv centerXi x).re x :=
  (centerXi_analytic x (mem_univ _)).differentiableAt.hasDerivAt.real_of_complex

lemma xi_expansion : Expansion centerXiReal (coefficients centerXi) :=
  expansion_of_entire (fun z => (centerXi_analytic z (mem_univ _)).differentiableAt)

lemma xi_deriv_expansion : Expansion (deriv centerXiReal) (coefficients (deriv centerXi)) := by
  have h : Differentiable ℂ (deriv centerXi) :=
    fun z => (centerXi_analytic z (mem_univ _)).deriv.differentiableAt
  have he : deriv centerXiReal = fun x : ℝ => (deriv centerXi x).re :=
    funext fun x => (xi_deriv x).deriv
  rw [he]
  exact expansion_of_entire h

lemma even_real (x : ℝ) : centerXiReal (-x) = centerXiReal x := by
  rw [centerXiReal, Complex.ofReal_neg, centerXi_even]
  rfl

lemma odd_real (x : ℝ) : deriv centerXiReal (-x) = -deriv centerXiReal x := by
  have h := deriv_comp_neg centerXiReal x
  rw [show (fun x => centerXiReal (-x)) = centerXiReal from funext even_real] at h
  exact neg_eq_iff_eq_neg.mp h.symm

def xiCoeff : ℕ → ℕ → ℝ :=
  numerator (coefficients centerXi) (coefficients (deriv centerXi))

theorem xi_entire : Entire xiCoeff := numerator_entire xi_expansion xi_deriv_expansion

theorem xi_law (x y : ℝ) : (x+y) * K xiCoeff 0 0 x y =
    deriv centerXiReal x * centerXiReal y + deriv centerXiReal y * centerXiReal x :=
  numerator_law xi_expansion xi_deriv_expansion even_real odd_real x y

end HPGen.Series

namespace HPGen

/-- The logarithmic derivative is defined without consulting a zero list. -/
def xiM (x : ℝ) : ℝ := deriv centerXiReal x / centerXiReal x

/-- Evaluated by an entire numerator, also when x+y = 0. -/
def xiL (x y : ℝ) : ℝ :=
  Series.K Series.xiCoeff 0 0 x y / (centerXiReal x * centerXiReal y)

theorem xiM_der (hpos : ∀ x, 0 < centerXiReal x) :
    ∀ x, 0 < x → HasDerivAt centerXiReal (xiM x * centerXiReal x) x := by
  intro x _
  rw [xiM, div_mul_cancel₀ _ (hpos x).ne', (Series.xi_deriv x).deriv]
  exact Series.xi_deriv x

theorem xiL_law (hpos : ∀ x, 0 < centerXiReal x) (x y : ℝ) :
    (x+y) * xiL x y = xiM x + xiM y := by
  rw [xiL, ← mul_div_assoc, Series.xi_law, xiM, xiM]
  field_simp [(hpos x).ne', (hpos y).ne']

def xiJets (hpos : ∀ x, 0 < centerXiReal x) :
    Jets (fun x y => centerXiReal x * centerXiReal y * xiL x y) := by
  have he : (fun x y => centerXiReal x * centerXiReal y * xiL x y) =
      Series.K Series.xiCoeff 0 0 := by
    funext x y
    rw [xiL, mul_div_cancel₀ _ (mul_pos (hpos x) (hpos y)).ne']
  rw [he]
  exact Series.xi_entire.jets

def xiAxis (hpos : ∀ x, 0 < centerXiReal x)
    (hdec : Tendsto (fun x => xiM x / x) atTop (𝓝 0)) : Axis xiM xiL where
  pos := hpos
  der := xiM_der hpos
  law := xiL_law hpos
  series := xiJets hpos
  decay := hdec

#print axioms xiM_der
#print axioms xiL_law
#print axioms xiJets
#print axioms xiAxis

end HPGen

