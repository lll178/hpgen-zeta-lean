import HPGenParseval
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.DiscreteSubset
noncomputable section
open Complex Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace HPGen
open Layers

/-- Fill isolated removable singularities, with no choice of an enumeration. -/
def regular (f : ℂ → ℂ) (a : ℂ) : ℂ := limUnder (𝓝[≠] a) f

theorem regular_eq {f : ℂ → ℂ} {a : ℂ} (hf : DifferentiableAt ℂ f a) :
    regular f a = f a :=
  (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

theorem regular_diff {f : ℂ → ℂ} {a : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ f z)
    (hr : Tendsto (fun z => (z-a)*f z) (𝓝[≠] a) (𝓝 0)) :
    DifferentiableAt ℂ (regular f) a := by
  let g (z : ℂ) := (z-a)*f z
  have h0 : g a = 0 := by simp [g]
  have hg : AnalyticAt ℂ g a := by
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hd] with z hz
      exact (differentiableAt_id.sub_const a).mul hz
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, h0]
      exact hr
  have he : f =ᶠ[𝓝[≠] a] dslope g a := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [dslope_of_ne _ hz, slope_def_field, h0, sub_zero]
    exact (mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz)).symm
  have hu : DifferentiableAt ℂ (dslope g a) a := (hg.dslope a).differentiableAt
  apply hu.congr_of_eventuallyEq
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE
  · filter_upwards [hd, he] with z hdz hez
    exact (regular_eq hdz).trans hez
  · exact ((hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm).limUnder_eq

theorem circle_factor (z : ℂ) {r : ℝ} (hz : ‖z‖ = r) :
    ‖z^2+(r:ℂ)^2‖ = 2 * |z.re| * r := by
  have he : z^2 + (r:ℂ)^2 = 2*(z.re:ℂ)*z := by
    rw [← hz, ← ofReal_pow, ← normSq_eq_norm_sq, ← mul_conj, ← ofReal_ofNat (n := 2), ← ofReal_mul, ← add_conj]
    ring
  rw [he, norm_mul, norm_mul, Complex.norm_two, norm_real, Real.norm_eq_abs, hz]

/-- The factor z²+r² removes the apparent divergence of the graph resolvent
at the two imaginary points of a circle. -/
theorem circle_bound {f : ℂ → ℂ} {r C : ℝ} (hr : 0 < r) (hc : 0 ≤ C)
    (hd : ∀ z : ℂ, ‖z‖ ≤ r → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, z.re ≠ 0 → |z.re| * ‖f z‖ ≤ C)
    {x : ℝ} (hx : 0 < x) (hl : x < r) :
    r * ‖f x‖ ≤ 2*C := by
  let g : ℂ → ℂ := fun z => (z^2+(r:ℂ)^2)*f z
  have hg : DifferentiableOn ℂ g (closedBall (0:ℂ) r) := by
    intro z hz
    have hh := hd z (by simpa using hz)
    exact (((differentiableAt_id.pow 2).add_const ((r:ℂ)^2)).mul hh).differentiableWithinAt
  have hdg : DiffContOnCl ℂ g (ball (0:ℂ) r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact hg
  have hg' : ‖g x‖ ≤ 2*C*r := by
    apply norm_le_of_forall_mem_frontier_norm_le (isBounded_ball) hdg
    · intro z hz
      rw [frontier_ball _ hr.ne', mem_sphere, dist_zero_right] at hz
      rw [show g z = _ from rfl, norm_mul, circle_factor z hz]
      by_cases hn : z.re = 0
      · simp only [hn, abs_zero, mul_zero, zero_mul]
        positivity
      · exact (show 2 * |z.re| * r * ‖f z‖ = 2*(|z.re| * ‖f z‖)*r by ring).le.trans
          (by gcongr; exact hb z hn)
    · apply subset_closure
      simpa [Real.norm_eq_abs, abs_of_pos hx] using hl
  have hn : ‖(x:ℂ)^2+(r:ℂ)^2‖ = x^2+r^2 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  unfold g at hg'
  rw [norm_mul, hn] at hg'
  apply (mul_le_mul_iff_left₀ hr).mp
  nlinarith [mul_nonneg (sq_nonneg x) (norm_nonneg (f x))]


theorem xi_ne_near (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, centerXi z ≠ 0 :=
  (centerXi_analytic a (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun h => xi_finite_order _ (analyticOrderAt_eq_top.mpr h))

theorem finite_poles (r : ℝ) :
    ∃ s : Finset ℝ, (∀ t ∈ s, t ≠ 0) ∧
      ∀ t : ℝ, t ≠ 0 → |t| ≤ r → centerXi (t * I) = 0 → t ∈ s := by
  classical
  have hcod : {z | centerXi z ≠ 0} ∈ codiscreteWithin (closedBall (0:ℂ) r) := by
    apply mem_codiscreteWithin_iff_forall_mem_nhdsNE.mpr
    exact fun z _ => mem_of_superset (xi_ne_near z) (fun _ hw => Or.inl hw)
  let T := (isCompact_closedBall (0:ℂ) r).finite_sdiff_of_mem_codiscreteWithin hcod
  refine ⟨(T.toFinset.image Complex.im).erase 0, fun _ hp => (Finset.mem_erase.mp hp).1,?_⟩
  intro t ht hr hz
  refine Finset.mem_erase.mpr ⟨ht,Finset.mem_image.mpr ⟨t*I, T.mem_toFinset.mpr ⟨?_,?_⟩,?_⟩⟩
  · simpa [norm_mul, Real.norm_eq_abs] using hr
  · exact fun hn => hn hz
  · simp


def part (w : ℝ → ℝ) (s : Finset ℝ) (z : ℂ) : ℂ :=
  ∑ t ∈ s, (w t : ℂ) / (z - t*I)

theorem part_diff (w : ℝ → ℝ) (s : Finset ℝ) {z : ℂ}
    (h : ∀ t ∈ s, z ≠ t * I) : DifferentiableAt ℂ (part w s) z := by
  unfold part
  refine DifferentiableAt.fun_sum (𝕜 := ℂ) (x := z) (u := s)
    (A := fun (t : ℝ) (a : ℂ) => (w t : ℂ) / (a - t*I)) ?_
  intro t ht
  have ha : DifferentiableAt ℂ (fun a : ℂ => a - t*I) z := by fun_prop
  exact (differentiableAt_const (w t : ℂ)).fun_div ha (sub_ne_zero.mpr (h t ht))

theorem part_bound {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) (s : Finset ℝ) {z : ℂ}
    (hz : z.re ≠ 0) : |z.re| * ‖part w s z‖ ≤ ∑ t ∈ s, w t := by
  unfold part
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg z.re)).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have hn : |z.re| ≤ ‖z - t*I‖ := by simpa using abs_re_le_norm (z - t*I)
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg (hw t), ← mul_div_assoc,
    div_le_iff₀ ((abs_pos.mpr hz).trans_le hn), mul_comm]
  exact mul_le_mul_of_nonneg_left hn (hw t)

theorem part_residue (w : ℝ → ℝ) (s : Finset ℝ) (t : ℝ) :
    Tendsto (fun z => (z - t*I) * part w s z) (𝓝[≠] (t*I))
      (𝓝 (if t ∈ s then (w t:ℂ) else 0)) := by
  classical
  have h (b : ℝ) : Tendsto (fun z : ℂ => (z - t*I) * ((w b:ℂ) / (z - b*I)))
      (𝓝[≠] (t*I)) (𝓝 (if b = t then (w t:ℂ) else 0)) := by
    by_cases hb : b = t
    · subst b
      simp only [↓reduceIte]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hn : z - t*I ≠ 0 := sub_ne_zero.mpr hz
      field_simp
    simp only [hb, ↓reduceIte]
    have hn : (t:ℂ) * I - b*I ≠ 0 :=
      sub_ne_zero.mpr (fun h => hb (ofReal_injective (mul_right_cancel₀ I_ne_zero h.symm)))
    have ht : ContinuousAt (fun z : ℂ => (z - t*I) * ((w b:ℂ) / (z - b*I))) (t*I) := by
      fun_prop (disch := exact hn)
    simpa using ht.tendsto.mono_left nhdsWithin_le_nhds
  simpa [part, Finset.mul_sum] using tendsto_finsetSum s (fun b _ => h b)

theorem signed_sum_bound {w : ℝ → ℝ} (he : ∀ t : ℝ, t ≠ 0 → w (-t) = w t)
    (hp : ∀ t, 0 ≤ w t) (hs : Summable (fun p : PosTime => w p.val))
    {s : Finset ℝ} (hz : ∀ t ∈ s, t ≠ 0) :
    (∑ t ∈ s, w t) ≤ 2 * ∑' p : PosTime, w p.val := by
  classical
  let f (t : ℝ) : PosTime := if h : t ≠ 0 then ⟨|t|,abs_pos.mpr h⟩ else ⟨1,one_pos⟩
  let u := s.image f
  let P := u.image (fun p : PosTime => p.val)
  let N := u.image (fun p : PosTime => -p.val)
  have hc : s ⊆ P ∪ N := by
    intro t ht
    have hu : f t ∈ u := Finset.mem_image_of_mem _ ht
    have ha : (f t).val = |t| := by simp [f,hz t ht]
    apply Finset.mem_union.mpr
    rcases (hz t ht).lt_or_gt with hl|hg
    · right
      exact Finset.mem_image.mpr ⟨f t,hu,by simp [ha,abs_of_neg hl]⟩
    · left
      exact Finset.mem_image.mpr ⟨f t,hu,by simp [ha,abs_of_pos hg]⟩
  have hd : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp ht'
    linarith [p.property,q.property]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hc (fun i _ _ => hp i)).trans
  rw [Finset.sum_union hd]
  unfold P N
  rw [Finset.sum_image (fun p _ q _ heq => Subtype.ext heq),
    Finset.sum_image (fun p _ q _ heq => Subtype.ext (neg_injective heq))]
  have he' (p : PosTime) : w (-p.val) = w p.val := he _ p.property.ne'
  simp only [he', two_mul]
  have hb := hs.sum_le_tsum u (fun p _ => hp p.val)
  exact add_le_add hb hb

end HPGen
