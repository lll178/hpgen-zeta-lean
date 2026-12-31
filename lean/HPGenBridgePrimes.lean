import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! The rational degree-one places and their norm, directly in Mathlib. -/
noncomputable section
open NumberField IsDedekindDomain
namespace HPGen.Bound
open Rat.HeightOneSpectrum

abbrev RatPlace := HeightOneSpectrum (𝓞 ℚ)
abbrev RatFirst := {v : RatPlace // v.asIdeal.absNorm.Prime}

theorem rational_pnorm (v : RatPlace) : v.asIdeal.absNorm = natGenerator v := by
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h : (Ideal.span {(natGenerator v : 𝓞 ℚ)}).map e = v.asIdeal.map e := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact span_natGenerator v
  have he : Ideal.span {(natGenerator v : 𝓞 ℚ)} = v.asIdeal := by
    rw [← (Ideal.span _).comap_map_of_bijective e e.bijective, h,
      v.asIdeal.comap_map_of_bijective e e.bijective]
  rw [← he, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

def rationalPlaces : RatFirst ≃ {n : ℕ // n.Prime} where
  toFun v := ⟨v.1.asIdeal.absNorm,v.2⟩
  invFun p := ⟨primesEquiv.symm p, by rw [rational_pnorm]; apply prime_natGenerator⟩
  left_inv v := by
    apply Subtype.ext
    have he : (⟨v.1.asIdeal.absNorm,v.2⟩ : Nat.Primes) = primesEquiv v.1 :=
      Subtype.ext (rational_pnorm _)
    exact (congrArg (primesEquiv (R := 𝓞 ℚ)).symm he).trans
      (primesEquiv.symm_apply_apply v.1)
  right_inv p := by
    apply Subtype.ext
    change ((primesEquiv (R := 𝓞 ℚ)).symm p).asIdeal.absNorm = p.val
    rw [rational_pnorm]
    exact congrArg Subtype.val ((primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p)

theorem rationalPlaces_norm (v : RatFirst) : v.1.asIdeal.absNorm = (rationalPlaces v).val := rfl

#print axioms rational_pnorm
#print axioms rationalPlaces
end HPGen.Bound

