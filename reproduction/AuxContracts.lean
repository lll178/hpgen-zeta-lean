import GaussianModel.Foundations.Flow.Defs
/- Interface types for the isolated replays. This file has no import from
   the Hecke statement or any Orbit module. -/
open NumberField GaussianFoundations
namespace HPReview
def Normality : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], (IdeleGroup.principalSubgroup (𝓞 K) K).Normal
def PositivePower : Prop :=
  ∀ {Z : Flow} {a b : Z}, 0 < Z.pos a → 0 < Z.pos b → a ∈ Subgroup.zpowers b →
    ∃ k : ℕ, a = b ^ k
end HPReview

