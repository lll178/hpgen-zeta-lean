import HPGenSource
import HPGenTheta
import HPGenProbe
import HPGenShift
import Mathlib.MeasureTheory.Function.Holder

open MeasureTheory Set Complex
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section
namespace HPGen.Moment

/-- A bounded exponential multiplier on the original unweighted half line. -/
theorem attenuation_mem {h : ℝ} (hh : 0 < h) :
    MemLp (fun t : ℝ => (Real.exp ((-h/2)*t) : ℂ)) ∞ half := by
  apply memLp_top_of_bound
    (show Continuous (fun t : ℝ => (Real.exp ((-h/2)*t) : ℂ)) by fun_prop).aestronglyMeasurable 1
  apply ae_restrict_of_forall_mem measurableSet_Ici
  intro t ht
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht

def attenuation {h : ℝ} (hh : 0 < h) : Wave half →L[ℂ] Wave half :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL half ∞ 2 2 ((attenuation_mem hh).toLp _)

theorem attenuation_value {h : ℝ} (hh : 0 < h) (u : Wave half) :
    ∀ᵐ t ∂half, attenuation hh u t = (Real.exp ((-h/2)*t) : ℂ) * u t := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((attenuation_mem hh).toLp _) u, (attenuation_mem hh).coeFn_toLp] with t ht hv
  change attenuation hh u t = (((attenuation_mem hh).toLp _) t) * u t at ht
  rw [ht,hv]

theorem attenuation_symm {h : ℝ} (hh : 0 < h) (u v : Wave half) :
    ⟪attenuation hh u, v⟫_ℂ = ⟪u, attenuation hh v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [attenuation_value hh u, attenuation_value hh v] with t hu hv
  simp only [RCLike.inner_apply, hu, hv, map_mul, Complex.conj_ofReal]
  ring

theorem attenuation_injective {h : ℝ} (hh : 0 < h) :
    Function.Injective (attenuation hh) := by
  intro u v he
  apply Lp.ext
  have hu := attenuation_value hh u
  rw [he] at hu
  filter_upwards [hu, attenuation_value hh v] with t ht htv
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (ht.symm.trans htv)

/-- Injectivity and symmetry suffice, with no use of an unbounded reciprocal. -/
theorem attenuation_dense {h : ℝ} (hh : 0 < h) : DenseRange (attenuation hh) := by
  let M := LinearMap.range (attenuation hh).toLinearMap
  have ho : Mᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hz : ⟪attenuation hh (attenuation hh v), v⟫_ℂ = 0 :=
      (M.mem_orthogonal v).mp hv _ ⟨attenuation hh v,rfl⟩
    rw [attenuation_symm,inner_self_eq_zero] at hz
    exact attenuation_injective hh (hz.trans (map_zero _).symm)
  change Dense (M : Set (Wave half))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← M.orthogonal_orthogonal_eq_closure, ho]
  exact Submodule.bot_orthogonal_eq_top

/-- Intertwining for any delayed signal given the usual zero-extension law.
The null sets in representatives are moved using translation invariance. -/
theorem attenuation_delay {h a : ℝ} (hh : 0 < h) (R : Wave half →L[ℂ] Wave half)
    (hr : ∀ v : Wave half, ∀ᵐ t ∂half, R v t = if a ≤ t then v (t-a) else 0)
    (u : Wave half) :
    attenuation hh (R u) = (Real.exp ((-h/2)*a) : ℂ) • R (attenuation hh u) := by
  have hshift := (measurePreserving_sub_right (volume : Measure ℝ) a).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict (attenuation_value hh u))
  apply Lp.ext
  filter_upwards [attenuation_value hh (R u), hr u, hr (attenuation hh u),
    Lp.coeFn_smul (Real.exp ((-h/2)*a) : ℂ) (R (attenuation hh u)), ae_restrict_of_ae hshift]
    with t ht hu hv hs hw
  rw [ht, hu, hs, Pi.smul_apply, smul_eq_mul, hv]
  by_cases hta : a ≤ t
  · rw [ite_eq_left hta, ite_eq_left hta, hw (sub_nonneg.mpr hta), ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add]
    ring_nf
  · simp [hta]

theorem attenuated_source_total {h : ℝ} (hh : 0 < h)
    {R : ℝ → Wave half →L[ℂ] Wave half}
    (hr : ∀ a ≥ 0, ∀ v : Wave half, ∀ᵐ t ∂half, R a v t = if a ≤ t then v (t-a) else 0)
    (hq : Dense (Submodule.span ℂ (Set.range fun a : Ici (0:ℝ) => R a (sourceMoment 0)) :
      Set (Wave half))) :
    Dense (Submodule.span ℂ (Set.range fun a : Ici (0:ℝ) =>
      R a (attenuation hh (sourceMoment 0))) : Set (Wave half)) := by
  exact HPGen.attenuation_total hq (attenuation hh) (attenuation_dense hh)
    (fun a => ⟨_,attenuation_delay hh (R a) (hr a a.2) (sourceMoment 0)⟩)

theorem attenuation_probe {h x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    attenuation hh (probe x) = probe (x+h) := by
  apply Lp.ext
  filter_upwards [attenuation_value hh (probe x),probe_value hx,probe_value (add_pos hx hh)]
    with t ht hp hq
  rw [ht,hp,hq,← Complex.ofReal_mul,← Real.exp_add]
  ring_nf

theorem delay_laplace {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x)
    (R : Wave half →L[ℂ] Wave half)
    (hr : ∀ v : Wave half, ∀ᵐ t ∂half, R v t = if a ≤ t then v (t-a) else 0)
    (u : Wave half) :
    ⟪R u, probe x⟫_ℂ = (Real.exp ((-x/2)*a) : ℂ) * ⟪u, probe x⟫_ℂ := by
  let f (t : ℝ) := (Real.exp ((-x/2)*t) : ℂ) * conj (u t)
  have hu : ⟪u, probe x⟫_ℂ = ∫ t, f t ∂half := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [probe_value hx] with t ht
    rw [RCLike.inner_apply,ht]
  have hshift :
      (∫ t, (if a ≤ t then f (t-a) else 0) ∂half) = ∫ t, f t ∂half := by
    rw [half, ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
    conv_rhs => rw [← integral_sub_right_eq_self _ a]
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    by_cases hat : a ≤ t
    · simp [Set.indicator,hat,ha.trans hat,sub_nonneg.mpr hat]
    · simp [Set.indicator,hat,sub_nonneg]
  rw [hu, ← hshift, ← integral_const_mul, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hr u,probe_value hx] with t ht hp
  rw [RCLike.inner_apply,ht,hp]
  by_cases hat : a ≤ t
  · simp only [hat, ↓reduceIte, f]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  · simp [hat]

theorem attenuated_delay_laplace {h a x : ℝ} (hh : 0 < h) (ha : 0 ≤ a) (hx : 0 < x)
    (R : Wave half →L[ℂ] Wave half)
    (hr : ∀ v : Wave half, ∀ᵐ t ∂half, R v t = if a ≤ t then v (t-a) else 0)
    (u : Wave half) :
    ⟪R (attenuation hh u), probe x⟫_ℂ =
      (Real.exp ((-x/2)*a) : ℂ) * ⟪u, probe (x+h)⟫_ℂ := by
  rw [delay_laplace ha hx R hr, attenuation_symm, attenuation_probe hh hx]

/-- Both delayed Laplace laws reduce to undelayed scalar identities.
The attenuation and all of its domain properties are constructed here. -/
def sourceThetaColumns {h : ℝ} (hh : 0 < h)
    {R : ℝ → Wave half →L[ℂ] Wave half}
    (hr : ∀ a ≥ 0, ∀ v : Wave half, ∀ᵐ t ∂half, R a v t = if a ≤ t then v (t-a) else 0)
    {F : ℝ → ℝ} {Ξ : ℂ → ℂ} {μ : Measure ℝ}
    {T : Wave half →ₗᵢ[ℂ] Lp ℂ 2 μ}
    (g : Wave half) (C : Ici (0:ℝ) → ℝ → ℂ) (D : ℝ → ℂ)
    (tf : ∀ i : Ici (0:ℝ), ∀ᵐ t ∂μ, T (R i (attenuation hh (sourceMoment 0))) t =
      C i t * Ξ (2 * ↑t * I + ↑h))
    (tg : ∀ i : Ici (0:ℝ), ∀ᵐ t ∂μ, T (R i g) t = C i t * Ξ (2 * ↑t * I - ↑h))
    (lf : ∀ x, 0 < x → ⟪sourceMoment 0, probe (x+h)⟫_ℂ = D x * ↑(F (x+h)))
    (lg : ∀ x, 0 < x → ⟪g, probe x⟫_ℂ = D x * ↑(F (x-h))) :
    ThetaColumns (fun i : Ici (0:ℝ) => R i (sourceMoment 0)) F Ξ probe μ T h where
  f i := R i (attenuation hh (sourceMoment 0))
  g i := R i g
  B := attenuation hh
  denseAttenuation := attenuation_dense hh
  attenuation i := ⟨_,attenuation_delay hh (R i) (hr i i.2) _⟩
  C := C
  D i x := (Real.exp ((-x/2)*i) : ℂ) * D x
  tf := tf
  tg := tg
  lf x hx i := by
    rw [attenuated_delay_laplace hh i.2 hx (R i) (hr i i.2), lf x hx, mul_assoc]
  lg x hx i := by
    rw [delay_laplace i.2 hx (R i) (hr i i.2), lg x hx, mul_assoc]

theorem real_attenuated_total {h : ℝ} (hh : 0 < h)
    (hb : ∀ n, ∀ δ : ℝ, 0 < δ → CutoffBounds (fun a => R a) sourceMoment n δ) :
    Dense (Submodule.span ℂ (Set.range fun a : Ici (0:ℝ) =>
      R a (attenuation hh (sourceMoment 0))) : Set (Wave half)) :=
  attenuated_source_total hh (R := R) (fun a _ => R_value a) (real_shift_total hb)

/-- With the actual delay, it suffices to compute the two *undelayed* Laplace and
Fourier transforms plus the translation law of the Fourier transform. -/
def realSourceThetaColumns {h : ℝ} (hh : 0 < h)
    {F : ℝ → ℝ} {Ξ : ℂ → ℂ} {μ : Measure ℝ}
    {T : Wave half →ₗᵢ[ℂ] Lp ℂ 2 μ}
    (g : Wave half) (P : ℝ → ℝ → ℂ) (C D : ℝ → ℂ)
    (hP : ∀ a ≥ 0, ∀ v, ∀ᵐ t ∂μ, T (R a v) t = P a t * T v t)
    (tf : ∀ᵐ t ∂μ, T (attenuation hh (sourceMoment 0)) t = C t * Ξ (2 * ↑t * I + ↑h))
    (tg : ∀ᵐ t ∂μ, T g t = C t * Ξ (2 * ↑t * I - ↑h))
    (lf : ∀ x, 0 < x → ⟪sourceMoment 0, probe (x+h)⟫_ℂ = D x * ↑(F (x+h)))
    (lg : ∀ x, 0 < x → ⟪g, probe x⟫_ℂ = D x * ↑(F (x-h))) :
    ThetaColumns (fun i : Ici (0:ℝ) => R i (sourceMoment 0)) F Ξ probe μ T h := by
  refine sourceThetaColumns hh (R := R) (fun a _ => R_value a) g
    (fun i t => P i t * C t) D ?_ ?_ lf lg
  · intro i
    filter_upwards [hP i i.2 (attenuation hh (sourceMoment 0)),tf] with t ht hv
    rw [ht,hv,mul_assoc (P i t) (C t)]
  · intro i
    filter_upwards [hP i i.2 g,tg] with t ht hv
    rw [ht,hv,mul_assoc (P i t) (C t)]

#print axioms real_attenuated_total
#print axioms realSourceThetaColumns
#print axioms sourceThetaColumns
#print axioms attenuated_delay_laplace
#print axioms attenuation_dense
#print axioms attenuated_source_total
end HPGen.Moment

