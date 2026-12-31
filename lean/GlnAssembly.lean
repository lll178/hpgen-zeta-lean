import GaussianModel.Foundations.Assembly.RiemannHypothesis
import GlnFacts

/-! This final link requires the full upstream assembly on the same toolchain.
Only the capacity estimate is applied. -/
namespace HPGen.Gln

theorem assembled : HPGen.Conclusion :=
  actualComplete (GaussianFoundations.Join.weilBound ℚ)

#print axioms HPGen.Gln.assembled
end HPGen.Gln

