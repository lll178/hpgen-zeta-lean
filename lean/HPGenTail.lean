import HPGenSource
import HPGenCausal

/-! Transfer unit-segment variation to an unweighted cutoff estimate. -/
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace HPGen.Moment
open HPGen.Bound

/-- One translated exponential for each unit strip of the convolution. -/
def tail (x : ℝ) : ℝ := (Iic (0:ℝ)).indicator (fun y => Real.exp (1/16*y)) x

private lemma tail_nonneg (x : ℝ) : 0 ≤ tail x := by
  unfold tail
  exact indicator_nonneg (fun y _ => (Real.exp_pos _).le) x

private lemma tail_int : Integrable tail := by
  exact (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/16) 0).integrable_indicator
    measurableSet_Iic

private lemma tail_area (k : ℕ) : (∫ t : ℝ, tail (k-t)) = 16 := by
  rw [integral_sub_left_eq_self tail volume k]
  unfold tail
  rw [integral_indicator measurableSet_Iic, integral_exp_mul_Iic (by norm_num)]
  norm_num

def stripTail (N : ℕ) (t : ℝ) := ∑ k ∈ Finset.range N, tail (k-t)

private lemma strip_integrable (N : ℕ) : Integrable (stripTail N) := by
  exact integrable_finsetSum _ fun k _ => tail_int.comp_sub_left (k:ℝ)

private lemma strip_area (N : ℕ) : (∫ t, stripTail N t) = N * 16 := by
  unfold stripTail
  rw [integral_finsetSum (Finset.range N) (fun k _ => tail_int.comp_sub_left (k:ℝ))]
  simp [tail_area]

private lemma exp_step (N : ℕ) (t : ℝ) :
    (Real.exp (1/16)-1) * stripTail N t ≤ Real.exp (1/16*(N-t)) := by
  induction N with
  | zero => simp [stripTail]; exact (Real.exp_pos _).le
  | succ N ih =>
    have hle : tail (N-t) ≤ Real.exp (1/16*(N-t)) := by
      unfold tail
      by_cases hh : (N:ℝ)-t ∈ Iic 0
      · rw [indicator_of_mem hh]
      · rw [indicator_of_notMem hh]; exact (Real.exp_pos _).le
    have h := mul_le_mul_of_nonneg_left hle
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1/16)))
    rw [stripTail, Finset.sum_range_succ, Nat.cast_succ, show 1/16*((N:ℝ)+1-t) =
      1/16 + 1/16*(N-t) by ring, Real.exp_add]
    unfold stripTail at ih
    linarith

theorem strip_uniform (N : ℕ) (t : ℝ) :
    stripTail N t ≤ Real.exp (1/16)/(Real.exp (1/16)-1) := by
  rw [le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))), mul_comm]
  induction N with
  | zero => simp [stripTail]; exact (Real.exp_pos _).le
  | succ N ih =>
    by_cases hh : (N:ℝ) ≤ t
    · exact (exp_step _ t).trans (Real.exp_le_exp.mpr (by push_cast; linarith))
    · rw [stripTail, Finset.sum_range_succ, tail, indicator_of_notMem
          (show (N:ℝ)-t ∉ Iic 0 by simpa using hh), add_zero]
      exact ih

def price (b : ℝ → ℝ) (T : ℕ) (t : ℝ) :=
  ∑ k ∈ Finset.range (2*(T+1)), (∫ a in Icc (k:ℝ) (k+1), |b a|) * tail (k-t)

private lemma price_le {b : ℝ → ℝ} {L : ℝ}
    (h : ∀ r : ℝ, 0 ≤ r → (∫ a in Icc r (r+1), |b a|) ≤ L) (T : ℕ) (t : ℝ) :
    price b T t ≤ L * stripTail (2*(T+1)) t := by
  unfold price stripTail
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (h k (Nat.cast_nonneg _)) (tail_nonneg _)


/-- The constants do not have to be uniform in the underlying window. -/
theorem transfer {b : ℝ → ℝ} (hb : UnitVariation b) {v : ℕ → Wave half}
    {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ T, ∀ᵐ t ∂half, ‖v T t‖ ≤ D / (T+1:ℝ) * price b T t) :
    ∃ C : ℝ, (∀ T, Integrable (fun t => ‖v T t‖) half) ∧
    (∀ T, (∫ t, ‖v T t‖ ∂half) ≤ C) ∧
    (∀ T, ∀ᵐ t ∂half, ‖v T t‖ ≤ C / (T+1:ℝ)) := by
  obtain ⟨L,hL,hbL⟩ := hb
  let g (T : ℕ) (t : ℝ) := (D*L / (T+1:ℝ)) * stripTail (2*(T+1)) t
  have hg (T : ℕ) : Integrable (g T) :=
    (strip_integrable _).const_mul _
  have hge (T : ℕ) : ∀ᵐ t ∂half, ‖v T t‖ ≤ g T t := by
    filter_upwards [h T] with t ht
    exact ht.trans ((mul_le_mul_of_nonneg_left (price_le hbL T t)
      (by positivity : 0 ≤ D / (T+1:ℝ))).trans_eq (by unfold g; ring))
  have hi (T : ℕ) : Integrable (fun t => ‖v T t‖) half := by
    apply ((hg T).restrict (s := Ici 0)).mono' (Lp.memLp _).aestronglyMeasurable.norm
    simpa only [norm_norm] using hge T
  let K : ℝ := Real.exp (1/16)/(Real.exp (1/16)-1)
  refine ⟨max (32*D*L) (D*L*K), hi, ?_, ?_⟩
  · intro T
    apply le_max_of_le_left
    refine (integral_mono_ae (hi T) (hg T).restrict (hge T)).trans ?_
    have hnn : 0 ≤ᵐ[volume] g T := by
      filter_upwards with t
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => tail_nonneg _)
    refine (setIntegral_le_integral (hg T) hnn).trans ?_
    unfold g
    rw [integral_const_mul, strip_area]
    push_cast
    have hpos : 0 < (T+1:ℝ) := by positivity
    apply le_of_eq
    field_simp
    ring
  · intro T
    filter_upwards [hge T] with t ht
    refine ht.trans ?_
    refine (mul_le_mul_of_nonneg_left (strip_uniform _ _) (by positivity :
      0 ≤ D*L / (T+1:ℝ))).trans ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Pointwise transfer remaining after the causal identity. For the analytic
application choose ν from smooth f, and w T j a from the density times
the Taylor coefficient. Only the pointwise Taylor remainder is required,
with no L¹ or L² estimate, decay in T, or uniformity across windows
beyond what is displayed. -/
def LocalRemainder (R : ℝ → Wave half → Wave half) (n : ℕ) (δ : ℝ)
    (f : ℝ → ℝ) : Prop :=
  ∃ (ν : Measure ℝ) (w : ℕ → ℕ → ℝ → ℂ) (F : ℕ → Wave half) (D : ℝ),
    IsProbabilityMeasure ν ∧ (∀ᵐ a ∂ν, a ∈ Icc 0 δ) ∧ 0 ≤ D ∧
    (∀ T, ∀ᵐ t ∂half, ‖(F T - target R sourceMoment n ν) t‖ ≤
      ‖target R sourceMoment n ν t‖) ∧
    (∀ᵐ t ∂half, ∀ᶠ T : ℕ in atTop, (F T - target R sourceMoment n ν) t = 0) ∧
    (∀ T, ∀ᵐ t ∂half, ‖(F T - approx R sourceMoment n half w T) t‖ ≤
      D / (T+1:ℝ) * price (density f) T t)

theorem source_delay_of_local {R : ℝ → Wave half →L[ℂ] Wave half}
    (hR : ∀ a ≥ 0, ∀ b ≥ 0, ∀ v, R a (R b v) = R (a+b) v)
    (hc : ∀ v, ContinuousOn (fun a => R a v) (Ici 0))
    (h0 : ∀ v, R 0 v = v)
    (h : ∀ n, ∀ δ : ℝ, 0 < δ → ∃ (f : ℝ → ℝ) (d Y C : ℝ),
      Window f d ∧ PrimeUpper f Y C ∧
      LocalRemainder (fun a => R a) n δ f) :
    Dense (Submodule.span ℂ (Set.range fun a : Ici (0:ℝ) => R a (sourceMoment 0)) :
      Set (Wave half)) := by
  apply source_delay_total hR hc h0
  intro n δ hδ
  obtain ⟨f,d,Y,C,hf,hu,ν,w,F,D,hν,hs,hD,h1,h2,hr⟩ := h n δ hδ
  obtain ⟨B,h3,h4,h5⟩ := transfer (prime_to_variation hf hu)
    (v := fun T => F T - approx (fun a => R a) sourceMoment n half w T) hD hr
  exact ⟨ν,half,w,F,B,hν,hs,ae_restrict_mem measurableSet_Ici,h1,h2,h3,h4,h5⟩

end HPGen.Moment
#print axioms HPGen.Moment.source_delay_of_local

