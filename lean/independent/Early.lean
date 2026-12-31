import GlnFacts
import GaussianModel.Foundations.Assembly.RiemannHypothesis

/- Audit of the logical strength of the delay-density conclusion, with
no appeal to the assembled theorem, the Gram operator, or any zero-location
result. Only the integer source and its Laplace formula are needed. -/
noncomputable section
open MeasureTheory Set Complex HPGen HPGen.Moment HPGen.Laplace HPGen.Bound
open scoped InnerProductSpace
namespace HPIndependent

theorem sourceFree (hq : Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half)))
    {z : ℂ} (hz : 0 < z.re) : Q z ≠ 0 := by
  let e := fun t : ℝ => Complex.exp (-z * t)
  have mem : MemLp e 2 half := by
    apply (memLp_two_iff_integrable_sq_norm
      (show Continuous e by unfold e; fun_prop).aestronglyMeasurable).mpr
    have h : Integrable (fun t : ℝ => Real.exp ((-2*z.re)*t)) half :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (by linarith) _)
    convert h using 1
    ext t
    simp only [e, Complex.norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero, sq, ← Real.exp_add]
    ring_nf
  let u : Wave half := mem.toLp _
  have eu : ∀ᵐ t ∂half, u t = e t := mem.coeFn_toLp
  have hu : u ≠ 0 := by
    intro heq
    have h : (∀ᵐ t ∂half, e t = 0) := by
      rw [heq] at eu
      filter_upwards [eu,Lp.coeFn_zero ℂ 2 half] with t he hz'
      exact he.symm.trans hz'
    have hz' : probe 1 = 0 := by
      apply Lp.ext
      filter_upwards [h] with t ht
      exact (Complex.exp_ne_zero _ ht).elim
    have hh := probe_gram 1 1 one_pos one_pos
    rw [hz'] at hh
    norm_num at hh
  intro hzero
  apply hu
  apply Dense.eq_zero_of_inner_right ℂ hq
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [inner_add_left, hp, hq, add_zero]
  | smul c p _ hp => rw [inner_smul_left, hp, mul_zero]
  | mem p hp =>
    obtain ⟨a,rfl⟩ := hp
    let f (t : ℝ) := (source t : ℂ) * e t
    have hshift : (∫ t, (if a.val ≤ t then f (t-a.val) else 0) ∂half) = Q z := by
      change _ = ∫ t, f t ∂half
      rw [half, ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
      conv_rhs => rw [← integral_sub_right_eq_self _ a.val]
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      by_cases hat : a.val ≤ t
      · simp [Set.indicator,hat,a.property.trans hat,sub_nonneg.mpr hat]
      · simp [Set.indicator,hat,sub_nonneg]
    calc
      _ = e a.val * Q z := by
        rw [← hshift, ← integral_const_mul,L2.inner_def]
        apply integral_congr_ae
        filter_upwards [R_source_ae a.val 0,eu] with t hs ht
        unfold delays
        rw [RCLike.inner_apply,ht,hs,pow_zero,mul_one,Complex.conj_ofReal]
        by_cases h : a.val ≤ t
        · simp only [h, ↓reduceIte, f, e, ofReal_sub]
          rw [mul_left_comm, ← Complex.exp_add]
          ring_nf
        · simp [h,source,not_le.mpr (sub_neg.mpr (lt_of_not_ge h))]
      _ = 0 := by rw [hzero,mul_zero]

/-- Delay density alone gives the zero-location statement. -/
theorem viaDensity (hq : Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half))) :
    _root_.RiemannHypothesis := by
  have hp (z : ℂ) (hz : 0 < z.re) : centerXi z ≠ 0 := by
    rw [center_eq (by linarith : -1/2 < z.re)]
    have h : 0 < ((1/2 : ℂ)+z).re := by simp; linarith
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero 3 ?_)
      (Gammaℝ_ne_zero_of_re_pos h)) (by norm_num)) (sourceFree hq ?_)
    · intro hh
      rw [hh,zero_re] at h
      exact lt_irrefl _ h
    · simp [hz]
  intro s hs hnt h1
  have h0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hs
    norm_num at hs
  have hg : Gammaℝ s ≠ 0 := by
    intro hG
    obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp hG
    cases n with
    | zero => exact h0 (by simpa using hn)
    | succ n => exact hnt ⟨n, by simpa only [Nat.cast_succ, neg_mul] using hn⟩
  rw [riemannZeta_def_of_ne_zero h0] at hs
  have hcomp := (div_eq_zero_iff.mp hs).resolve_right hg
  have hx : centerXi (s - 1/2) = 0 := by
    rw [centerXi_eq_completed h0 h1,hcomp,mul_zero,zero_div]
  rcases lt_trichotomy s.re (1/2) with h|h|h
  · exact (hp (-(s - 1/2)) (by simpa using h) ((centerXi_even _).trans hx)).elim
  · exact h
  · exact (hp (s - 1/2) (by simpa using h) hx).elim

theorem early : _root_.RiemannHypothesis :=
  viaDensity (HPGen.Gln.actualClosure (GaussianFoundations.Join.weilBound ℚ)).1

#print axioms sourceFree
#print axioms viaDensity
#print axioms early
end HPIndependent

