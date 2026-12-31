import HPGenBridge
import HPGenBridgePrimes

/-! Rational specialization. The only arithmetic estimate is the Weil input.
The other inputs are group, properness and normalization identities. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
namespace HPGen.Bound
open HPGen.Moment

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  {M : Measure G} [IsMulLeftInvariant M] {pos : G → ℝ} {sec : ℝ → G}
  {p : RatPlace → G}

instance HeightSplit.kernelCountable (h : HeightSplit pos sec) :
    SecondCountableTopology h.kernel :=
  inferInstanceAs (SecondCountableTopology (h.kernel : Set G))

def HeightSplit.ratCoordinates (h : HeightSplit pos sec)
    (hM : MeasurePreserving pos M volume)
    (hp : ∀ v, pos (p v) = Real.log (v.asIdeal.absNorm : ℝ)) :
    Coordinates M h.fibre pos (fun v : RatFirst => v.val.asIdeal.absNorm)
      (fun v => p v.val) :=
  h.coordinates hM rationalPlaces rationalPlaces_norm (fun v => hp v.val)

theorem rationalClosure (h : HeightSplit pos sec)
    (hM : MeasurePreserving pos M volume)
    (hp : ∀ v, pos (p v) = Real.log (v.asIdeal.absNorm : ℝ))
    (w : WeilInput M pos (fun v : RatFirst => v.val.asIdeal.absNorm) (fun v => p v.val)) :
    Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half)) ∧
    ∀ n, sourceMoment n ∈ (Submodule.span ℂ (Set.range delays)).topologicalClosure :=
  w.closure (h.ratCoordinates hM hp)

#print axioms HeightSplit.ratCoordinates
#print axioms rationalClosure
end HPGen.Bound

