import HPGenGraph
import Mathlib.Analysis.InnerProductSpace.Reproducing

noncomputable section
open Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace HPGen

def Joint (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ) (c : Fin n → ℂ),
    0 ≤ (∑ i, ∑ j, star (c i) * c j * (L (x i) (x j) : ℂ)).re

def liftL (L : ℝ → ℝ → ℝ) : Matrix ℝ ℝ (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun x y => (L x y : ℂ) • (1 : ℂ →L[ℂ] ℂ)

variable {L : ℝ → ℝ → ℝ}

theorem Joint.onFintype (h : Joint L) {ι : Type} [Fintype ι]
    (x : ι → ℝ) (c : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, star (c i) * c j * (L (x i) (x j) : ℂ)).re := by
  let e := (Fintype.equivFin ι).symm
  have hh := h _ (x ∘ e) (c ∘ e)
  simp only [Function.comp_apply] at hh
  refine le_trans hh (le_of_eq (congrArg Complex.re ?_))
  refine Fintype.sum_equiv e _ _ fun i => ?_
  exact Fintype.sum_equiv e _ _ fun j => rfl

theorem Joint.operator (h : Joint L) (hs : ∀ x y, L x y = L y x) :
    (liftL L).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply, liftL, hs j i]
  intro f
  have hh := h.onFintype (fun i : f.support => i.val) (fun i => f i)
  unfold Finsupp.sum
  change 0 ≤ Complex.re _
  refine le_trans hh (le_of_eq (congrArg Complex.re ?_))
  change (∑ i ∈ f.support.attach, ∑ j ∈ f.support.attach, _) = _
  rw [← Finset.sum_attach f.support (fun x => ∑ y ∈ f.support, ⟪liftL L y x (f x), f y⟫_ℂ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_attach f.support (fun y => ⟪liftL L y i.val (f i), f y⟫_ℂ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [liftL, RCLike.inner_apply, hs j.val i.val, mul_comm, mul_left_comm]

abbrev Space (L : ℝ → ℝ → ℝ) [Fact (liftL L).PosSemidef] := RKHS.OfKernel (liftL L)

variable [Fact (liftL L).PosSemidef]
def vec (L : ℝ → ℝ → ℝ) [Fact (liftL L).PosSemidef] (x : ℝ) : Space L :=
  RKHS.kerFun (Space L) x (1 : ℂ)

theorem vec_inner (x y : ℝ) : ⟪vec L x, vec L y⟫_ℂ = (L x y : ℂ) := by
  rw [vec, vec, RKHS.kerFun_inner, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
  simp [liftL]

theorem vec_total : Total (vec L) := by
  have h : (Submodule.span ℂ (Set.range (vec L))).topologicalClosure = ⊤ := by
    apply top_unique
    rw [← RKHS.kerFun_dense (Space L)]
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨x,z,rfl⟩
    have hz := Submodule.smul_mem (Submodule.span ℂ (Set.range (vec L))) z
      (Submodule.subset_span (Set.mem_range_self x))
    simpa [vec, ← map_smul] using hz
  exact fun x => show x ∈ (Submodule.span ℂ (Set.range (vec L))).topologicalClosure by rw [h]; trivial

theorem vec_cont (hc : Continuous (fun p : ℝ × ℝ => L p.1 p.2)) :
    Continuous (vec L) := by
  have ht : Continuous (RKHS.kerFun (Space L)) := by
    rw [← RKHS.continuous_kernel_iff_continuous_kerFun, RKHS.OfKernel.kernel_ofKernel]
    exact (Complex.continuous_ofReal.comp hc).smul
      (continuous_const (y := (1 : ℂ →L[ℂ] ℂ)))
  exact ht.clm_apply continuous_const

theorem vec_lim (hz : Tendsto (fun x => L x x) atTop (𝓝 0)) :
    Tendsto (vec L) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have he (x : ℝ) : ‖vec L x‖ = Real.sqrt (L x x) := by
    rw [← Real.sqrt_sq (norm_nonneg (vec L x)), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rw [vec_inner]; rfl
  simpa only [he, Real.sqrt_zero, Function.comp_def] using hz.sqrt

theorem vec_fits {m : ℝ → ℝ} (he : ∀ x y, (x+y) * L x y = m x + m y) :
    Fits (vec L) (fun x => (m x : ℂ)) := by
  intro x y
  rw [vec_inner]
  simpa only [Complex.ofReal_mul,Complex.ofReal_add] using congrArg Complex.ofReal (he x y)

/-- The graph and the real readout live in the *same* completed scalar kernel space. -/
theorem operator_of_joint {m : ℝ → ℝ}
    (he : ∀ x y, (x+y) * L x y = m x + m y) (hm : m 0 = 0)
    (hc : Continuous (fun p : ℝ × ℝ => L p.1 p.2))
    (hz : Tendsto (fun x => L x x) atTop (𝓝 0)) :
    IsSelfAdjoint (G (vec L)).toLinearPMap ∧
    ∀ x : ℝ, x ≠ 0 → ∃ p ∈ (G (vec L)).toLinearPMap.graph,
      (x : ℂ) • p.1 - I • p.2 = vec L 0 ∧
      ⟪vec L 0, p.1⟫_ℂ = (L 0 0 : ℂ) / (x : ℂ) - m x / (x : ℂ)^2 := by
  have hh := vec_fits he
  refine ⟨difference_selfAdjoint hh vec_total (vec_cont hc) (vec_lim hz), fun x hx => ?_⟩
  simpa only [vec_inner] using real_readout hh vec_total (vec_lim hz) (by simp [hm]) x hx

#print axioms HPGen.operator_of_joint
end HPGen
