import HPGenCompact
import HPGenExchange
import HPGenAverage
import HPGenFinite

/-! No Bochner read, remainder estimate, or semigroup law as an input. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
namespace HPGen.Moment
open HPGen.Bound

def delays (a : Ici (0:ℝ)) := R a (sourceMoment 0)

theorem exact_reads : DelayReads (fun a => R a) where
  average _ _ hf := delay_average (R := fun a => R a) hf (read_prob hf)
  finite := finite_read read_half

theorem real_dense
    (h : ∀ d : ℝ, 0 < d → ∃ (f : ℝ → ℝ) (Y C : ℝ), RealWindow f d Y C) :
    Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half)) :=
  source_delay_of_reads R_add R_cont R_zero exact_reads h

variable {Ω : Type} [Group Ω] [TopologicalSpace Ω] [IsTopologicalGroup Ω]
  [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
  {c : ℕ → Ω}

/-- The external prime estimate is used only here, in product coordinates. -/
theorem time_closure (h : ProductBound μ c) :
    Dense (Submodule.span ℂ (Set.range delays) : Set (Wave half)) :=
  source_delay_of_capacity R_add R_cont R_zero exact_reads h.to_capacity

theorem time_powers (h : ProductBound μ c) (k : ℕ) :
    sourceMoment k ∈ (Submodule.span ℂ (Set.range delays)).topologicalClosure :=
  time_closure h (sourceMoment k)

#print axioms exact_reads
#print axioms real_dense
#print axioms time_closure
#print axioms time_powers
end HPGen.Moment
