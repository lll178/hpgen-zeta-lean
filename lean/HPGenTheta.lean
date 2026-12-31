import HPGenReflect
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Complex Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace HPGen
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {q f g : ι → E} {F : ℝ → ℝ} {e : ℝ → E} {h : ℝ}

/-- Dense translates are preserved by a dense-range attenuation.
This does not assume that the original span is invariant under attenuation. -/
theorem attenuation_total (hq : Dense (Submodule.span ℂ (Set.range q) : Set E))
    (B : E →L[ℂ] E) (hB : DenseRange B)
    (hf : ∀ i, ∃ c : ℂ, B (q i) = c • f i) :
    Dense (Submodule.span ℂ (Set.range f) : Set E) := by
  apply (hB.dense_image B.continuous hq).mono
  rintro _ ⟨u, hu, rfl⟩
  change u ∈ Submodule.span ℂ (Set.range q) at hu
  change B u ∈ Submodule.span ℂ (Set.range f)
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    obtain ⟨c,hc⟩ := hf i
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu

/-- On the imaginary axis, evenness and conjugation turn the two shifted
completed transforms into conjugates. -/
theorem theta_reflect {Ξ : ℂ → ℂ} (heven : ∀ z, Ξ (-z) = Ξ z)
    (hreal : ∀ z, Ξ (conj z) = conj (Ξ z)) (t h : ℝ) :
    Ξ (2 * ↑t * I - ↑h) = conj (Ξ (2 * ↑t * I + ↑h)) := by
  rw [← hreal, ← heven (conj _)]
  congr 1
  simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- A frequency transform with the common phase and completion denominator
factored out gives equal *mixed* Gram entries for all pairs of delays. -/
theorem theta_equalGram {Ξ : ℂ → ℂ} (heven : ∀ z, Ξ (-z) = Ξ z)
    (hreal : ∀ z, Ξ (conj z) = conj (Ξ z))
    {μ : Measure ℝ} (T : E →ₗᵢ[ℂ] Lp ℂ 2 μ) (C : ι → ℝ → ℂ)
    (tf : ∀ i, ∀ᵐ t ∂μ, T (f i) t = C i t * Ξ (2 * ↑t * I + ↑h))
    (tg : ∀ i, ∀ᵐ t ∂μ, T (g i) t = C i t * Ξ (2 * ↑t * I - ↑h)) :
    ∀ i j, ⟪g i, g j⟫_ℂ = ⟪f i, f j⟫_ℂ := by
  intro i j
  rw [← T.inner_map_map, ← T.inner_map_map (f i), L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tf i, tf j, tg i, tg j] with t fi fj gi gj
  simp only [fi, fj, gi, gj, RCLike.inner_apply', theta_reflect heven hreal, map_mul,
    starRingEnd_self_apply]
  ring

/-- The elementary real Laplace pairing on the two columns uses the same
translation factor and denominator. Its ratio can be read on the dense span. -/
theorem theta_laplace (hh : 0 < h) (hF : ∀ x, 0 < x → 0 < F x)
    (D : ι → ℝ → ℂ)
    (lf : ∀ x, 0 < x → ∀ i, ⟪f i, e x⟫_ℂ = D i x * ↑(F (x+h)))
    (lg : ∀ x, 0 < x → ∀ i, ⟪g i, e x⟫_ℂ = D i x * ↑(F (x-h))) :
    ∀ x, 0 < x → ∀ i, ⟪g i, e x⟫_ℂ = ↑(F (x-h) / F (x+h)) * ⟪f i, e x⟫_ℂ := by
  intro x hx i
  have hn : (↑(F (x+h)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hF _ (add_pos hx hh)).ne'
  rw [lg x hx, lf x hx, Complex.ofReal_div]
  field_simp

/-- A real family of Laplace probes and the two Fourier columns, all before
passing to the Gram quotient. The variables C,D absorb known scalar factors. -/
structure ThetaColumns (q : ι → E) (F : ℝ → ℝ) (Ξ : ℂ → ℂ)
    (e : ℝ → E) (μ : Measure ℝ) (T : E →ₗᵢ[ℂ] Lp ℂ 2 μ) (h : ℝ) where
  f : ι → E
  g : ι → E
  B : E →L[ℂ] E
  denseAttenuation : DenseRange B
  attenuation : ∀ i, ∃ c : ℂ, B (q i) = c • f i
  C : ι → ℝ → ℂ
  D : ι → ℝ → ℂ
  tf : ∀ i, ∀ᵐ t ∂μ, T (f i) t = C i t * Ξ (2 * ↑t * I + ↑h)
  tg : ∀ i, ∀ᵐ t ∂μ, T (g i) t = C i t * Ξ (2 * ↑t * I - ↑h)
  lf : ∀ x, 0 < x → ∀ i, ⟪f i, e x⟫_ℂ = D i x * ↑(F (x+h))
  lg : ∀ x, 0 < x → ∀ i, ⟪g i, e x⟫_ℂ = D i x * ↑(F (x-h))

theorem theta_psd [CompleteSpace E] {Ξ : ℂ → ℂ} {m : ℝ → ℝ}
    {μ : Measure ℝ} {T : E →ₗᵢ[ℂ] Lp ℂ 2 μ}
    (hq : Dense (Submodule.span ℂ (Set.range q) : Set E))
    (heven : ∀ z, Ξ (-z) = Ξ z) (hreal : ∀ z, Ξ (conj z) = conj (Ξ z))
    (hF : ∀ x, 0 < x → 0 < F x)
    (hm : ∀ x, 0 < x → HasDerivAt F (m x * F x) x)
    (he : ∀ x y, 0 < x → 0 < y → ⟪e x, e y⟫_ℂ = ↑((2:ℝ)/(x+y)))
    (columns : ∀ h : ℝ, 0 < h → h < 1/2 → ThetaColumns q F Ξ e μ T h)
    (n : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (c : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, star (c i) * c j *
      (↑((m (x i) + m (x j)) / (x i + x j)) : ℂ)).re := by
  refine reflection_psd (ι := ι) hF hm he ?_ n x hx c
  intro b hb hsmall
  let d := columns b hb hsmall
  exact ⟨d.f,d.g,attenuation_total hq d.B d.denseAttenuation d.attenuation,
    theta_equalGram heven hreal T d.C d.tf d.tg, theta_laplace hb hF d.D d.lf d.lg⟩

#print axioms HPGen.theta_psd
end HPGen

