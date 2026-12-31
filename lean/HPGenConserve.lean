import HPGenConserveRegular
import HPGenConserveRaw
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.DiscreteSubset
noncomputable section
open Complex Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace HPGen
open Layers


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : ℝ → E} {m : ℝ → ℂ}


def rest (v : ℝ → E) (s : Finset ℝ) (z : ℂ) := raw v z - part (readoutMass v) s z

theorem rest_diff (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (s : Finset ℝ) {z : ℂ} (hn : z.re ≠ 0) : DifferentiableAt ℂ (rest v s) z := by
  have h0 : z ≠ 0 := by intro e; rw [e,zero_re] at hn; exact hn rfl
  have hf := centerXi_ne_off_axis h ht hc hz h.zero_value hr hn
  apply (raw_diff v h0 hf).fun_sub
  apply part_diff
  intro t _
  rintro rfl
  simp at hn

omit [CompleteSpace E] in
theorem rest_punct (v : ℝ → E) (s : Finset ℝ) (a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ (rest v s) z := by
  have aux (b : ℂ) : ∀ᶠ z in 𝓝[≠] a, z ≠ b := by
    by_cases he : a = b
    · subst b
      exact self_mem_nhdsWithin
    exact (continuousAt_id.eventually_ne he).filter_mono nhdsWithin_le_nhds
  have hts : ∀ᶠ z in 𝓝[≠] a, ∀ t ∈ s, z ≠ t*I :=
    (eventually_all_finset s).mpr (fun t _ => aux _)
  filter_upwards [aux 0, xi_ne_near a, hts] with z hz hf ht
  exact (raw_diff v hz hf).fun_sub (part_diff (readoutMass v) s ht)

theorem rest_regular (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {r : ℝ} {s : Finset ℝ} (hs : ∀ t ∈ s, t ≠ 0)
    (hcov : ∀ t : ℝ, t ≠ 0 → |t| ≤ r → centerXi (t * I) = 0 → t ∈ s)
    (a : ℂ) (ha : ‖a‖ ≤ r) : DifferentiableAt ℂ (regular (rest v s)) a := by
  apply regular_diff (rest_punct v s a)
  by_cases haxis : a.re = 0
  · let t := a.im
    have e : a = t * I := by apply Complex.ext <;> simp [t,haxis]
    have ht' : |t| ≤ r := by simpa [norm_mul,Real.norm_eq_abs] using
      (show ‖(t:ℂ) * I‖ ≤ r from e ▸ ha)
    rw [e]
    have hp := part_residue (readoutMass v) s t
    have hu : Tendsto (fun z => (z - t*I)*raw v z) (𝓝[≠] (t*I))
        (𝓝 (if t ∈ s then (readoutMass v t : ℂ) else 0)) := by
      by_cases ht0 : t = 0
      · have hnt : t ∉ s := fun hmem => hs t hmem ht0
        rw [ite_eq_right hnt, ht0,ofReal_zero,zero_mul]
        exact raw_zero_residue h ht hc hz hr
      have hh := raw_residue h ht hc hz hr ht0
      by_cases hmem : t ∈ s
      · simpa only [hmem,↓reduceIte] using hh
      have htn : centerXi (t * I) ≠ 0 := fun hzero => hmem (hcov t ht0 ht' hzero)
      have hm : readoutMass v t = 0 := not_ne_iff.mp
        (fun hm => htn ((readoutMass_nonzero h ht hc hz hr ht0).mp hm))
      simpa only [hm, ofReal_zero, ite_self] using hh
    have hv := hu.sub hp
    rw [sub_self] at hv
    apply hv.congr'
    exact Eventually.of_forall fun z => (mul_sub _ _ _).symm
  have hd := rest_diff h ht hc hz hr s haxis
  have hc' : ContinuousAt (fun z => (z-a)*rest v s z) a :=
    (continuousAt_id.sub continuousAt_const).mul hd.continuousAt
  simpa using hc'.tendsto.mono_left nhdsWithin_le_nhds


theorem rest_bound (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {s : Finset ℝ} (hs : ∀ t ∈ s, t ≠ 0) {z : ℂ} (hn : z.re ≠ 0) :
    |z.re| * ‖regular (rest v s) z‖ ≤ 2 * ‖v 0‖^2 := by
  rw [regular_eq (rest_diff h ht hc hz hr s hn), rest]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)).trans ?_
  rw [mul_add, two_mul]
  have hp : ∀ t : ℝ, 0 ≤ readoutMass v t := fun t =>
    (readoutMass_projection h ht hc t).symm ▸ sq_nonneg _
  obtain ⟨hm,hu⟩ := mass_bound h ht hc hz hr
  have hh := signed_sum_bound (fun _ => mass_even h ht hc hz hr) hp hm hs
  change (∑ t ∈ s, readoutMass v t) ≤ 2 * ∑' p, wt v p at hh
  exact add_le_add (raw_bound h ht hc hz hr hn) ((part_bound hp s hn).trans (by linarith))

theorem finite_cover_ineq (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    {x : ℝ} (hx : 0 < x) :
    ‖v 0‖^2 - ‖v x‖^2 ≤ 2 * ∑' p, wt v p := by
  by_contra! hd
  have hp : ∀ t : ℝ, 0 ≤ readoutMass v t := fun t => by
    rw [readoutMass_projection h ht hc]; exact sq_nonneg _
  have hdiff := sub_pos.mpr hd
  obtain ⟨r,hr'⟩ := exists_gt (max x
    (2 * (2 * ‖v 0‖^2) * x / ((‖v 0‖^2 - ‖v x‖^2) - 2 * ∑' p, wt v p)))
  have hxr := (le_max_left _ _).trans_lt hr'
  have hr0 := hx.trans hxr
  have he := (div_lt_iff₀ hdiff).mp ((le_max_right _ _).trans_lt hr')
  obtain ⟨s,hs,hs'⟩ := finite_poles r
  have hu := circle_bound hr0 (show 0 ≤ 2 * ‖v 0‖^2 by positivity)
    (rest_regular h ht hc hz hr hs hs') (fun _ => rest_bound h ht hc hz hr hs) hx hxr
  rw [regular_eq (rest_diff h ht hc hz hr s (z := x) hx.ne'),rest] at hu
  have hm := signed_sum_bound (fun _ => mass_even h ht hc hz hr) hp
    (mass_bound h ht hc hz hr).1 hs
  change (∑ t ∈ s, readoutMass v t) ≤ 2 * ∑' p, wt v p at hm
  have hl := (part_bound hp s (z := x) hx.ne').trans hm
  rw [ofReal_re,abs_of_pos hx] at hl
  have ha : ‖v 0‖^2 - ‖v x‖^2 ≤ x * ‖raw v x‖ := by
    have hab := congrArg norm (raw_real h ht hc hz hr hx)
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hx, norm_real, Real.norm_eq_abs] at hab
    rw [hab]
    exact le_abs_self _
  have hb := ha.trans (mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add (raw v x) (part (readoutMass v) s x)) hx.le)
  rw [mul_add] at hb
  linarith [mul_le_mul_of_nonneg_left hb hr0.le, mul_le_mul_of_nonneg_left hl hr0.le,
    mul_le_mul_of_nonneg_right hu hx.le]

theorem conservation (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x) :
    HasSum (wt v) (‖v 0‖^2 / 2) := by
  apply total_of_mass_lower h ht hc hz hr
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm]
  have he := (tendsto_const_nhds (x := ‖v 0‖^2)).sub (hz.norm.pow 2)
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at he
  exact le_of_tendsto he ((eventually_gt_atTop (0:ℝ)).mono
    (fun _ hx => finite_cover_ineq h ht hc hz hr hx))

#print axioms HPGen.conservation


theorem Axis.total_mass {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ} [Fact (liftL L).PosSemidef]
    (a : Axis m L) : HasSum (wt (vec L)) (‖vec L 0‖^2 / 2) :=
  conservation (vec_fits a.law) vec_total (vec_cont a.cont) (vec_lim a.vanish)
    (centerXi_tail a.der)

theorem Axis.det₂_full {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ} [Fact (liftL L).PosSemidef]
    (a : Axis m L) (z : ℂ) :
    graphDet (vec L) z = centerXi (I*z) / centerXi 0 :=
  a.det₂_of_total a.total_mass z

theorem Axis.eigenvectors_total {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ} [Fact (liftL L).PosSemidef]
    (a : Axis m L) : Dense (Submodule.span ℂ (Set.range (atomVec (vec L))) : Set (Space L)) :=
  atomVec_total (vec_fits a.law) vec_total (vec_cont a.cont) (vec_lim a.vanish)
    (centerXi_tail a.der) a.total_mass

#print axioms HPGen.Axis.total_mass
#print axioms HPGen.Axis.det₂_full
#print axioms HPGen.Axis.eigenvectors_total

end HPGen
