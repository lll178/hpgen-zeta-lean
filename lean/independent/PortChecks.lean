import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.SymmetricFamilies
import GaussianModel.Foundations.Cube.Centre.LatticeBuilding
import GaussianModel.Foundations.Flag.MonotoneFunctions
import GaussianModel.Foundations.Cube.Volumes.ConvexDuality
namespace GaussianFoundations
section
variable {L : Lin} {ι : Type}
example (X Y : L.Sub ι) : X ≤ Y ↔ ∀ ⦃x : ι → L.M⦄, x ∈ X.group → x ∈ Y.group := Iff.rfl
example : (inferInstance : PartialOrder (L.Sub ι)) =
  PartialOrder.ofSetLike (L.Sub ι) (B := ι → L.M) := rfl
end
namespace Converse
variable {L : Lin} [World L] [Sheaves L] {s : Shape}
example (X Y : Fam L s) : X ≤ Y ↔ ∀ ⦃x : Vec L s⦄, (∀ T, x T ∈ X.fib T) → ∀ T, x T ∈ Y.fib T := Iff.rfl
example : (inferInstance : PartialOrder (Fam L s)) =
  PartialOrder.ofSetLike (Fam L s) (B := Vec L s) := rfl
end Converse
namespace Cube.Space
open Filter
variable {α : Type*} [Lattice α] [Building α]
example (X : Lim α) : vl X = limUnder 𝒩 (fun n => vl (X.1 n)) := rfl
example (a : ℝ) (X : Lim α) (n : ℕ) : (tw a X).1 n = tw a (X.1 n) := rfl
end Cube.Space
namespace Flag
open MeasureTheory Set
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α]
example (Y : α) (t : ℝ) : ind Y t = if t ≤ 0 then ⊤ else if t ≤ 1 then Y else ⊥ := rfl
example (Y : α) : (ind Y).law = (volume.restrict (Ioc 0 (rk (⊤ : α)))).map
  ((Iic (rk Y)).indicator fun _ => (1 : ℝ)) := by
    unfold ind
    erw [law_ofVar]
end Flag
namespace Cube.CubeVolumes
open Set
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
example {V : Set E} (hV : IsCompact V) (hc : Convex ℝ V) (hne : V.Nonempty) {I : Type*}
    (f : I → E → ℝ) (hf : ∀ i, Continuous (f i))
    (ha : ∀ i x y (t : ℝ), f i ((1 - t) • x + t • y) = (1 - t) * f i x + t * f i y)
    (hadd : ∀ i j, ∃ k, ∀ x ∈ V, f k x = f i x + f j x) (h : ∀ i, ∃ x ∈ V, 0 ≤ f i x) :
    ∃ x ∈ V, ∀ i, 0 ≤ f i x := minimax hV hc hne f hf ha hadd h
end Cube.CubeVolumes
end GaussianFoundations
open NumberField
example {K : Type} [Field K] [NumberField K] (P : Ideal (𝓞 K)) :
  P.absNorm = Nat.card (𝓞 K ⧸ P) := Ideal.absNorm_eq_natCard P
example {K : Type} [Field K] [NumberField K] :
  (⊥ : Ideal (𝓞 K)).absNorm = Nat.card (𝓞 K ⧸ (⊥ : Ideal (𝓞 K))) := Ideal.absNorm_eq_natCard _
#check GaussianFoundations.Cube.CubeVolumes.minimax

