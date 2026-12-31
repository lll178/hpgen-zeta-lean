import HPGenSource
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace HPGen.Moment


abbrev Whole := Wave (volume : Measure ℝ)

private lemma ext_mem (v : Wave half) : MemLp ((Ici (0:ℝ)).indicator (v : ℝ → ℂ)) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet).mpr (Lp.memLp v)

def extendZero : Wave half →ₗᵢ[ℂ] Whole where
  toFun v := (ext_mem v).toLp _
  map_add' v w := by
    apply Lp.ext
    refine (ext_mem (v+w)).coeFn_toLp.trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ici).mp (Lp.coeFn_add v w)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [(ext_mem v).coeFn_toLp,(ext_mem w).coeFn_toLp] with t hv hw
    simp only [Pi.add_apply, hv, hw]
    by_cases h : t ∈ Ici (0:ℝ) <;> simp [h]
  map_smul' c v := by
    apply Lp.ext
    refine (ext_mem (c • v)).coeFn_toLp.trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ici).mp (Lp.coeFn_smul c v)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [(ext_mem v).coeFn_toLp] with t hv
    simp only [Pi.smul_apply, hv, RingHom.id_apply]
    by_cases h : t ∈ Ici (0:ℝ) <;> simp [h]
  norm_map' v := by
    change ‖(ext_mem v).toLp _‖ = ‖v‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici.nullMeasurableSet,
      Lp.norm_def]

theorem extendZero_ae (v : Wave half) :
    (extendZero v : ℝ → ℂ) =ᵐ[volume] (Ici (0:ℝ)).indicator (v : ℝ → ℂ) :=
  (ext_mem v).coeFn_toLp

private def projectHalfₗ : Whole →ₗ[ℂ] Wave half where
  toFun v := ((Lp.memLp v).restrict (Ici 0)).toLp _
  map_add' v w := by
    apply Lp.ext
    refine ((Lp.memLp (v+w)).restrict (Ici 0)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_add v w)) ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    exact (((Lp.memLp v).restrict (Ici 0)).coeFn_toLp.add
      ((Lp.memLp w).restrict (Ici 0)).coeFn_toLp).symm
  map_smul' c v := by
    apply Lp.ext
    refine ((Lp.memLp (c • v)).restrict (Ici 0)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_smul c v)) ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [((Lp.memLp v).restrict (Ici 0)).coeFn_toLp] with t ht
    simp [ht]

def projectHalf : Whole →L[ℂ] Wave half :=
  projectHalfₗ.mkContinuous 1 fun v => by
    change ‖((Lp.memLp v).restrict (Ici 0)).toLp _‖ ≤ _
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem projectHalf_ae (v : Whole) :
    (projectHalf v : ℝ → ℂ) =ᵐ[half] (v : ℝ → ℂ) :=
  ((Lp.memLp v).restrict (Ici 0)).coeFn_toLp


private def back (a : ℝ) : C(ℝ,ℝ) := ⟨fun t => t-a, continuous_id.sub continuous_const⟩

private lemma back_mp (a : ℝ) : MeasurePreserving (back a) volume volume :=
  measurePreserving_sub_right volume a

def translateFull (a : ℝ) : Whole →ₗᵢ[ℂ] Whole :=
  Lp.compMeasurePreservingₗᵢ ℂ (back a) (back_mp a)

theorem translate_ae (a : ℝ) (v : Whole) :
    (translateFull a v : ℝ → ℂ) =ᵐ[volume] fun t => v (t-a) :=
  Lp.coeFn_compMeasurePreserving v (back_mp a)

theorem translate_cont (v : Whole) : Continuous (fun a => translateFull a v) := by
  have hb : Continuous back :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.sub continuous_fst)
  exact (continuous_const (y := v)).compMeasurePreservingLp hb back_mp (by norm_num)

def R (a : ℝ) : Wave half →L[ℂ] Wave half :=
  projectHalf.comp ((translateFull a).toContinuousLinearMap.comp extendZero.toContinuousLinearMap)

theorem R_continuous (v : Wave half) : Continuous (fun a => R a v) :=
  projectHalf.continuous.comp (translate_cont (extendZero v))

theorem R_cont (v : Wave half) : ContinuousOn (fun a => R a v) (Ici 0) :=
  (R_continuous v).continuousOn

theorem R_apply_ae (a : ℝ) (v : Wave half) :
    (R a v : ℝ → ℂ) =ᵐ[half] fun t => (Ici (0:ℝ)).indicator (v : ℝ → ℂ) (t-a) := by
  have h := ((back_mp a).quasiMeasurePreserving.ae_eq_comp (extendZero_ae v))
  have g := (translate_ae a (extendZero v)).trans h
  exact (projectHalf_ae (translateFull a (extendZero v))).trans (ae_restrict_of_ae g)

/-- A choice-free equality on any representative of the half-axis L² class. -/
theorem R_value (a : ℝ) (v : Wave half) :
    ∀ᵐ t ∂half, R a v t = if a ≤ t then v (t-a) else 0 := by
  filter_upwards [R_apply_ae a v] with t ht
  rw [ht]
  simp only [Set.indicator_apply, Set.mem_Ici, sub_nonneg]

theorem R_zero (v : Wave half) : R 0 v = v := by
  apply Lp.ext
  refine (R_apply_ae 0 v).trans ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0:ℝ)))] with t ht
  rw [sub_zero, indicator_of_mem ht]


theorem extend_R (a : ℝ) (ha : 0 ≤ a) (v : Wave half) :
    extendZero (R a v) = translateFull a (extendZero v) := by
  apply Lp.ext
  refine (extendZero_ae _).trans ?_
  refine ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ici).mp (R_apply_ae a v)).trans ?_
  refine EventuallyEq.trans ?_ ((translate_ae a (extendZero v)).trans
    ((back_mp a).quasiMeasurePreserving.ae_eq_comp (extendZero_ae v))).symm
  filter_upwards with t
  change (Ici (0:ℝ)).indicator (fun x => (Ici (0:ℝ)).indicator (v : ℝ → ℂ) (x-a)) t =
    (Ici (0:ℝ)).indicator (v : ℝ → ℂ) (t-a)
  by_cases h : 0 ≤ t
  · exact indicator_of_mem h _
  · have hn : t-a < 0 := by linarith
    rw [indicator_of_notMem (show t ∉ Ici (0:ℝ) from h),
      indicator_of_notMem (show t-a ∉ Ici (0:ℝ) from not_le.mpr hn)]

theorem R_norm (a : ℝ) (ha : 0 ≤ a) (v : Wave half) :
    ‖R a v‖ = ‖v‖ := by
  rw [← extendZero.norm_map (R a v), extend_R a ha, (translateFull a).norm_map, extendZero.norm_map]

theorem R_add (a : ℝ) (ha : 0 ≤ a) (b : ℝ) (hb : 0 ≤ b) (v : Wave half) :
    R a (R b v) = R (a+b) v := by
  apply extendZero.injective
  rw [extend_R a ha, extend_R b hb, extend_R (a+b) (add_nonneg ha hb)]
  apply Lp.ext
  refine (translate_ae a _).trans ?_
  refine EventuallyEq.trans ((back_mp a).quasiMeasurePreserving.ae_eq_comp
    (translate_ae b (extendZero v))) ?_
  refine EventuallyEq.trans ?_ (translate_ae (a+b) _).symm
  filter_upwards with t
  change (extendZero v) (t-a-b) = (extendZero v) (t-(a+b))
  rw [sub_add_eq_sub_sub]

/-- For the actual counting source the indicator disappears by zero extension. -/
theorem R_source_ae (a : ℝ) (n : ℕ) :
    (R a (sourceMoment n) : ℝ → ℂ) =ᵐ[half]
      fun t => (Bound.source (t-a) : ℂ) * ((t-a : ℝ) : ℂ)^n := by
  refine (R_apply_ae _ _).trans ?_
  have h := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ici).mp
    (source_mem_pow n).coeFn_toLp
  refine ae_restrict_of_ae (((back_mp a).quasiMeasurePreserving.ae_eq_comp h).trans ?_)
  filter_upwards with t
  change (Ici (0:ℝ)).indicator (fun x => (Bound.source x : ℂ) * (x:ℂ)^n) (t-a) = _
  by_cases hta : 0 ≤ t-a
  · exact indicator_of_mem hta _
  · rw [indicator_of_notMem (show t-a ∉ Ici (0:ℝ) from hta)]
    simp [Bound.source,hta]

theorem real_shift_total (hb : ∀ n, ∀ δ : ℝ, 0 < δ →
    CutoffBounds (fun a => R a) sourceMoment n δ) :
    Dense (Submodule.span ℂ (Set.range fun a : Ici (0:ℝ) => R a (sourceMoment 0)) :
      Set (Wave half)) :=
  source_delay_total R_add R_cont R_zero hb

#print axioms HPGen.Moment.R_source_ae
#print axioms HPGen.Moment.R_norm
#print axioms HPGen.Moment.real_shift_total

end HPGen.Moment
