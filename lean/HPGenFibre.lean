import HPGenWindow
/-! The compact-fibre average is carried out here. The translation law,
the input window and the uniform fibrewise estimate are data, not axioms. -/
noncomputable section
open MeasureTheory Set
namespace HPGen.Bound

def primes (y : ℝ) := (Finset.Ioc 0 ⌊Real.exp y⌋₊).filter Nat.Prime

structure Fibre {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (d : ℝ) where
  u : ℝ → ℝ
  H : ℕ → ℝ → Ω → ℝ
  cont : Continuous u
  nn : ∀ v, 0 ≤ u v
  nz : u ≠ 0
  band : ∀ v ∉ Icc (-d) d, u v = 0
  int : ∀ n y, Integrable (H n y) μ
  law : ∀ n y, (∫ z, H n y z ∂μ) = u (Real.log n - y)
  C : ℝ
  Y : ℝ
  upper : ∀ y, Y ≤ y → ∀ z, (∑ n ∈ primes (y+d), Real.log n * H n y z)
    ≤ Real.exp y * mass u + C * Real.exp (y/2)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℝ} (W : Fibre μ d)

theorem Fibre.average (y : ℝ) (hy : W.Y ≤ y) :
    (∑ n ∈ primes (y+d), Real.log n * W.u (Real.log n-y)) ≤
      Real.exp y * mass W.u + W.C * Real.exp (y/2) := by
  have hi (n : ℕ) (_ : n ∈ primes (y+d)) :
      Integrable (fun z => Real.log n * W.H n y z) μ := (W.int n y).const_mul _
  have H := integral_mono (integrable_finsetSum _ hi)
    (integrable_const (Real.exp y * mass W.u + W.C * Real.exp (y/2))) (W.upper y hy)
  rw [integral_finsetSum _ hi] at H
  simpa only [integral_const_mul, W.law, integral_const, probReal_univ, one_smul] using H


theorem Fibre.real_window : RealWindow W.u d W.Y W.C :=
  ⟨W.cont,W.nn,W.nz,W.band,W.average⟩

/-- Input at all widths in normalized compact-fibre coordinates. -/
def Capacity {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ d : ℝ, 0 < d → Nonempty (Fibre μ d)

theorem Capacity.small (h : Capacity μ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (g : ℝ → ℝ) (Y C : ℝ), Window g (δ/2) ∧ PrimeUpper g Y C ∧
      IsProbabilityMeasure (probability g) ∧ (∀ᵐ x ∂probability g, x ∈ Icc 0 δ) ∧
      CausalIdentity g source ∧ UnitVariation (density g) := by
  obtain ⟨w⟩ := h (δ/4) (by positivity)
  simpa only [show 2 * (δ/4) = δ/2 by ring, show 4 * (δ/4) = δ by ring] using
    prepare w.real_window

#print axioms HPGen.Bound.Capacity.small
end HPGen.Bound
