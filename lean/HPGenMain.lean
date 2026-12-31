import HPGenClass
import HPGenFourier
import HPGenEnd

/-! Typed interface to the external class-group estimate, with actual
half-line shifts and the angular Plancherel transform. There is deliberately
no import of the GaussianModel assembly or any conclusion on zero locations.
The formula below has the same quantifier order as the upstream declaration.
The input still needs to be instantiated in the external environment. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Complex
open scoped InnerProductSpace
namespace HPGen.Bound

variable {G : Type} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G]
  {V : Type} {Ω : Type} [CommGroup Ω] [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  [IsTopologicalGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [SecondCountableTopology Ω]

/-- Interface, not an axiom. K = ℚ, V is the type of degree-one places. -/
def WeilInput (M : Measure G) (pos : G → ℝ) (pn : V → ℕ) (p : V → G) : Prop :=
  ∀ (χ : G →ₜ* Circle) (d : ℝ), 0 < d → ∃ f : G → ℝ, Continuous f ∧
    HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧
    (∀ u, f u ≠ 0 → ‖(χ u : ℂ) - 1‖ < d ∧ |pos u| < d) ∧
    ∃ C Y : ℝ, ∀ z, Y ≤ pos z →
      (∑' v, Real.log (pn v) * f (p v * z⁻¹)) ≤
        Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u ∂M) + C * Real.exp (pos z/2)

variable {M : Measure G} {μ : Measure Ω} {pos : G → ℝ} {pn : V → ℕ} {p : V → G}
  [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]

omit [BorelSpace G] in
theorem WeilInput.trivial_character (w : WeilInput M pos pn p) : ClassEstimate M pos pn p := by
  intro d hd
  obtain ⟨f,h1,h2,h3,h4,h5,hu⟩ := w 1 d hd
  exact ⟨f,h1,h2,h3,h4,(fun u h => (h5 u h).2),hu⟩

theorem WeilInput.closure (w : WeilInput M pos pn p) (A : Coordinates M μ pos pn p) :
    Dense (Submodule.span ℂ (Set.range Moment.delays) : Set (Moment.Wave Moment.half)) ∧
    ∀ n, Moment.sourceMoment n ∈ (Submodule.span ℂ (Set.range Moment.delays)).topologicalClosure :=
  ⟨A.closure w.trivial_character, Moment.time_powers (A.pull w.trivial_character)⟩

open HPGen.Moment

def physicalTransform
    (response : ∀ h : ℝ, ∀ hh : 0 < h, h < 1/2 → Response angularT h hh) : Transform where
  ν := angularMeasure
  T := angularT
  P := angularPhase
  action := angular_shift
  response := response

/-- Everything up to the mass balance is unconditional on that balance.
FullReadout exposes its final implication separately. -/
theorem WeilInput.spectral {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (w : WeilInput M pos pn p) (A : Coordinates M μ pos pn p)
    (response : ∀ h : ℝ, ∀ hh : 0 < h, h < 1/2 → Response angularT h hh)
    (a : Axis m L) :
    Joint L ∧ Spectral L m ∧
    ∃ f : Fact (liftL L).PosSemidef, @FullReadout (@Space L f) _ _ _ (@vec L f) :=
  end_to_end (A.pull w.trivial_character) (physicalTransform response) a

#print axioms WeilInput.trivial_character
#print axioms WeilInput.closure
#print axioms WeilInput.spectral
end HPGen.Bound
