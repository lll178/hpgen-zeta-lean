import HPGenComplete
import GlnInput

open GaussianFoundations GaussianFoundations.Ideles HPGen.Bound
namespace HPGen.Gln

theorem complete (f : Facts ℚ) (w : WeilBound ℚ) : HPGen.Conclusion :=
  letI := f
  rationalComplete (height ℚ) Facts.measurePreserving_pos pos_primeClass (input w)

#print axioms HPGen.Gln.complete
end HPGen.Gln

