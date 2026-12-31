import HPGenSource

noncomputable section
open MeasureTheory Set Complex
open scoped InnerProductSpace
namespace HPGen.Moment

theorem probe_mem {x : ℝ} (hx : 0 < x) :
    MemLp (fun t : ℝ => (Real.exp ((-x/2)*t) : ℂ)) 2 half := by
  apply (memLp_two_iff_integrable_sq_norm
    (show Continuous (fun t : ℝ => (Real.exp ((-x/2)*t) : ℂ)) by fun_prop).aestronglyMeasurable).mpr
  have h : Integrable (fun t : ℝ => Real.exp (-x*t)) half :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (by linarith) _)
  convert h using 1
  ext t
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
  ring_nf

def probe (x : ℝ) : Wave half :=
  if hx : 0 < x then (probe_mem hx).toLp _ else 0

theorem probe_value {x : ℝ} (hx : 0 < x) :
    ∀ᵐ t ∂half, probe x t = (Real.exp ((-x/2)*t) : ℂ) := by
  rw [probe,dite_eq_left hx]
  exact (probe_mem hx).coeFn_toLp

theorem probe_gram (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ⟪probe x, probe y⟫_ℂ = ↑((2:ℝ)/(x+y)) := by
  have hneg : -(x+y)/2 < 0 := by linarith
  rw [L2.inner_def]
  calc
    _ = ∫ t : ℝ, (Real.exp ((-(x+y)/2)*t) : ℂ) ∂half := by
      apply integral_congr_ae
      filter_upwards [probe_value hx,probe_value hy] with t htx hty
      rw [htx,hty,RCLike.inner_apply, Complex.conj_ofReal, ← ofReal_mul, ← Real.exp_add]
      ring_nf
    _ = _ := by
      rw [integral_complex_ofReal, half, integral_Ici_eq_integral_Ioi,
        integral_exp_mul_Ioi hneg, mul_zero, Real.exp_zero]
      congr 1
      field_simp

#print axioms probe_gram
end HPGen.Moment
