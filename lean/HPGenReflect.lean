import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace HPGen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*}

/-- Data before the extension or the projection. The two families are the
attenuated and reflected delayed columns at one fixed displacement. -/
structure ReflectionFrame (F : ℝ → ℝ) (e : ℝ → E) (h : ℝ) (f g : ι → E) : Prop where
  total : Dense (Submodule.span ℂ (Set.range f) : Set E)
  equalGram : ∀ i j, ⟪g i, g j⟫_ℂ = ⟪f i, f j⟫_ℂ
  laplace : ∀ x, 0 < x → ∀ i,
    ⟪g i, e x⟫_ℂ = ↑(F (x-h) / F (x+h)) * ⟪f i, e x⟫_ℂ

variable {F m : ℝ → ℝ} {e : ℝ → E} {h : ℝ} {f g : ι → E}

/-- The initial span is dense, with no independence hypothesis on delays.
The rank defect is handled by extending on the common coefficient space. -/
theorem ReflectionFrame.extend [CompleteSpace E]
    (H : ReflectionFrame F e h f g) :
    ∃ V : E →ₗᵢ[ℂ] E, (∀ i, V (f i) = g i) ∧
      ∀ x, 0 < x → ∀ u : E,
        ⟪V u, e x⟫_ℂ = ↑(F (x-h) / F (x+h)) * ⟪u, e x⟫_ℂ := by
  let U := Finsupp.linearCombination ℂ f
  let W := Finsupp.linearCombination ℂ g
  have hd : DenseRange U := by
    change Dense ((Finsupp.linearCombination ℂ f).range : Set E)
    rw [Finsupp.range_linearCombination]
    exact H.total
  have hn : ∀ a, ‖W a‖ = ‖U a‖ := by
    intro a
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (U a)]
    simp only [W, U, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, H.equalGram]
  let V := W.extendOfIsometry hd hn
  have heq (a) : V (U a) = W a := W.extendOfIsometry_eq hd hn a
  refine ⟨V, ?_, ?_⟩
  · intro i
    simpa only [U, W, Finsupp.linearCombination_single, one_smul] using
      heq (Finsupp.single i 1)
  intro x hx u
  refine hd.induction_on u (p := fun v =>
    ⟪V v, e x⟫_ℂ = ↑(F (x-h) / F (x+h)) * ⟪v, e x⟫_ℂ)
    (isClosed_eq (V.continuous.inner continuous_const)
      (continuous_const.mul (continuous_id.inner continuous_const))) ?_
  intro a
  rw [heq]
  simp only [W, U, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
    inner_smul_left, H.laplace x hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The actual projected vectors are characterized by a component in the range
and orthogonality to every reflected vector. No formula for an adjoint is assumed. -/
theorem ReflectionFrame.project [CompleteSpace E]
    (H : ReflectionFrame F e h f g)
    (he : ∀ x y, 0 < x → 0 < y → ⟪e x, e y⟫_ℂ = ↑((2:ℝ)/(x+y))) :
    ∃ (V : E →ₗᵢ[ℂ] E) (p : ℝ → E), (∀ i, V (f i) = g i) ∧
      (∀ x, 0 < x → (∃ u, e x - p x = V u) ∧ ∀ u, ⟪V u, p x⟫_ℂ = 0) ∧
      ∀ x y, 0 < x → 0 < y → ⟪p x, p y⟫_ℂ =
        ↑((1 - F (x-h) / F (x+h) * (F (y-h) / F (y+h))) * (2 / (x+y))) := by
  obtain ⟨V,hV,hr⟩ := H.extend
  let r (x : ℝ) : ℂ := ↑(F (x-h) / F (x+h))
  let p (x : ℝ) := e x - r x • V (e x)
  have hp (x) (hx : 0 < x) (u) : ⟪V u, p x⟫_ℂ = 0 := by
    dsimp only [p]
    rw [inner_sub_right, inner_smul_right, V.inner_map_map, hr x hx]
    exact sub_self _
  refine ⟨V, p, hV, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨r x • e x, by rw [map_smul]; exact sub_sub_cancel _ _⟩, hp x hx⟩
  intro x y hx hy
  have horth : ⟪p x, V (e y)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hp x hx, map_zero]
  calc
    ⟪p x, p y⟫_ℂ = ⟪p x, e y⟫_ℂ := by
      change ⟪p x, e y - r y • V (e y)⟫_ℂ = _
      rw [inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero]
    _ = _ := by
      change ⟪e x - r x • V (e x), e y⟫_ℂ = _
      rw [inner_sub_left, inner_smul_left, hr y hy, he x y hx hy]
      simp only [r, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_mul]
      ring

/-- First variation of the two translated factors on the real axis. -/
theorem reflected_deriv {x : ℝ} (hf : HasDerivAt F (m x * F x) x)
    (hn : F x ≠ 0) :
    HasDerivAt (fun b => F (x-b) / F (x+b)) (-2 * m x) 0 := by
  have h1 : HasDerivAt (fun b => F (x-b)) (m x * F x * -1) (0 : ℝ) :=
    HasDerivAt.comp (h₂ := F) 0 (by simpa only [sub_zero] using hf)
      ((hasDerivAt_id' (0:ℝ)).const_sub x)
  have h2 : HasDerivAt (fun b => F (x+b)) (m x * F x * 1) (0 : ℝ) :=
    HasDerivAt.comp (h₂ := F) 0 (by simpa only [add_zero] using hf)
      ((hasDerivAt_id' (0:ℝ)).const_add x)
  have hd := h1.div h2 (by simpa using hn)
  convert hd using 1
  simp only [sub_zero, add_zero]
  field_simp
  ring

/-- The finite-shift unscaled real Gram entry, well defined at zero shift. -/
def reflectionEntry (F : ℝ → ℝ) (x y b : ℝ) : ℝ :=
  (1 - F (x-b) / F (x+b) * (F (y-b) / F (y+b))) * (2 / (x+y))

theorem reflectionEntry_tendsto {x y : ℝ}
    (hfx : HasDerivAt F (m x * F x) x) (hfy : HasDerivAt F (m y * F y) y)
    (hnx : F x ≠ 0) (hny : F y ≠ 0) :
    Tendsto (fun b => (4*b)⁻¹ * reflectionEntry F x y b)
      (𝓝[>] 0) (𝓝 ((m x + m y) / (x+y))) := by
  have hp := (reflected_deriv hfx hnx).mul (reflected_deriv hfy hny)
  have hd : HasDerivAt (reflectionEntry F x y) (4 * ((m x + m y) / (x+y))) 0 := by
    convert (hp.const_sub 1).mul_const (2 / (x+y)) using 1
    · rfl
    simp only [sub_zero, add_zero, div_self hnx, div_self hny]
    ring
  have hz : reflectionEntry F x y 0 = 0 := by
    simp [reflectionEntry, div_self hnx, div_self hny]
  have ht := hd.tendsto_slope_zero_right.const_mul ((4 : ℝ)⁻¹)
  convert ht using 1
  · funext b
    simp only [zero_add, hz, sub_zero, smul_eq_mul]
    ring
  · ring_nf

theorem projection_gram_nonneg (n : ℕ) (p : Fin n → E) (c : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, star (c i) * c j * ⟪p i, p j⟫_ℂ).re := by
  have hn : 0 ≤ (⟪∑ i, c i • p i, ∑ i, c i • p i⟫_ℂ).re :=
    inner_self_nonneg (𝕜 := ℂ) (x := ∑ i, c i • p i)
  rw [sum_inner] at hn
  simpa only [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
    mul_comm, mul_left_comm, mul_assoc] using hn

theorem ReflectionFrame.entry_nonneg [CompleteSpace E]
    (H : ReflectionFrame F e h f g)
    (he : ∀ x y, 0 < x → 0 < y → ⟪e x, e y⟫_ℂ = ↑((2:ℝ)/(x+y)))
    (hh : 0 < h)
    (n : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (c : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, star (c i) * c j *
      (↑((4*h)⁻¹ * reflectionEntry F (x i) (x j) h) : ℂ)).re := by
  obtain ⟨_,p,_,_,hgram⟩ := H.project he
  have hl (i j : Fin n) :
      star (c i) * c j * (↑((4*h)⁻¹ * reflectionEntry F (x i) (x j) h) : ℂ) =
      ((↑((4*h)⁻¹) : ℂ) * (star (c i) * c j * ⟪p (x i),p (x j)⟫_ℂ)) := by
    rw [Complex.ofReal_mul, hgram _ _ (hx i) (hx j), mul_left_comm]
    rfl
  simp only [hl, ← Finset.mul_sum, Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) (projection_gram_nonneg n (p ∘ x) c)

/-- Infinitesimal joint Gram positivity follows from frames at small positive
displacements. No a priori positivity is required of the logarithmic derivative. -/
theorem reflection_psd [CompleteSpace E]
    (hF : ∀ x, 0 < x → 0 < F x)
    (hm : ∀ x, 0 < x → HasDerivAt F (m x * F x) x)
    (he : ∀ x y, 0 < x → 0 < y → ⟪e x, e y⟫_ℂ = ↑((2:ℝ)/(x+y)))
    (frames : ∀ h : ℝ, 0 < h → h < 1/2 → ∃ f g : ι → E, ReflectionFrame F e h f g)
    (n : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (c : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, star (c i) * c j *
      (↑((m (x i) + m (x j)) / (x i + x j)) : ℂ)).re := by
  let G (i j : Fin n) (b : ℝ) :=
    star (c i) * c j * (↑((4*b)⁻¹ * reflectionEntry F (x i) (x j) b) : ℂ)
  have hsum : Tendsto (fun b => ∑ i, ∑ j, G i j b)
      (𝓝[>] 0) (𝓝 (∑ i, ∑ j, star (c i) * c j *
        (↑((m (x i) + m (x j)) / (x i + x j)) : ℂ))) := by
    refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ fun j _ => ?_)
    have ht := reflectionEntry_tendsto (hm _ (hx i)) (hm _ (hx j))
      (hF _ (hx i)).ne' (hF _ (hx j)).ne'
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_mul _
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hsum)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1/2 by positivity))] with b hb hsmall
  obtain ⟨f,g,H⟩ := frames b hb hsmall
  exact H.entry_nonneg he hb n x hx c

#print axioms HPGen.reflection_psd
end HPGen

