import GaussianModel.Foundations.Ideles.Main
import GlnComplete
open GaussianFoundations HPGen.Moment
namespace HPGen.Gln

theorem actualClosure (w : WeilBound ℚ) :
    Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half)) ∧
    ∀ n, sourceMoment n ∈ (Submodule.span ℂ (Set.range delays)).topologicalClosure :=
  closure inferInstance w

theorem actualComplete (w : WeilBound ℚ) : HPGen.Conclusion :=
  complete inferInstance w

#print axioms HPGen.Gln.actualClosure
#print axioms HPGen.Gln.actualComplete
end HPGen.Gln

