import HPGenClosure
import HPGenAttenuation
import HPGenParseval

/-! Main conditional theorem. The arithmetic input is in product coordinates.
The four transform identities and the real analytic estimates are explicitly
separate from the inference of positivity. The last implication is the only
place that uses a lower bound for the mass of the atoms. -/
noncomputable section
open Complex Set MeasureTheory MeasureTheory.Measure Filter Topology
open scoped InnerProductSpace
namespace HPGen
open Moment HPGen.Bound

/-- The unshifted transform data. Only one column is free: the other is the
actual attenuated arithmetic source. -/
structure Response {ν : Measure ℝ} (T : Wave half →ₗᵢ[ℂ] Lp ℂ 2 ν)
    (h : ℝ) (hh : 0 < h) where
  g : Wave half
  C : ℝ → ℂ
  D : ℝ → ℂ
  plus : ∀ᵐ t ∂ν, T (attenuation hh (sourceMoment 0)) t =
    C t * centerXi (2 * ↑t * I + ↑h)
  minus : ∀ᵐ t ∂ν, T g t = C t * centerXi (2 * ↑t * I - ↑h)
  direct : ∀ x, 0 < x → ⟪sourceMoment 0, probe (x+h)⟫_ℂ =
    D x * ↑(centerXiReal (x+h))
  reflected : ∀ x, 0 < x → ⟪g, probe x⟫_ℂ = D x * ↑(centerXiReal (x-h))

structure Transform where
  ν : Measure ℝ
  T : Wave half →ₗᵢ[ℂ] Lp ℂ 2 ν
  P : ℝ → ℝ → ℂ
  action : ∀ a ≥ 0, ∀ v, ∀ᵐ t ∂ν, T (R a v) t = P a t * T v t
  response : ∀ h : ℝ, ∀ hh : 0 < h, h < 1/2 → Response T h hh

def Transform.columns (B : Transform) (h : ℝ) (hh : 0 < h) (hs : h < 1/2) :
    ThetaColumns delays centerXiReal centerXi probe B.ν B.T h :=
  let r := B.response h hh hs
  realSourceThetaColumns hh r.g B.P r.C r.D B.action r.plus r.minus r.direct r.reflected

variable {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

def FullReadout {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (v : ℝ → E) : Prop :=
  IsSelfAdjoint (G v).toLinearPMap ∧
  (∀ t : ℝ, (∃ w : E, w ≠ 0 ∧ (w,(t:ℂ) • w) ∈ (G v).toLinearPMap.graph) ↔
    riemannZeta (1/2 + t * I) = 0) ∧
  (∀ t : ℝ, t ≠ 0 → ‖(poleSpace v t).starProjection (v 0)‖^2 =
      (analyticOrderNatAt riemannZeta (1/2 + t * I) : ℝ) / t^2) ∧
  (∀ p : PosTime, Layers.count p.val (wt v p) =
    analyticOrderNatAt riemannZeta (1/2 + p.val * I)) ∧
  Summable (wt v) ∧ (∑' p, wt v p) ≤ ‖v 0‖^2 / 2 ∧
  (‖v 0‖^2 / 2 ≤ ∑' p, wt v p →
    Dense (Submodule.span ℂ (Set.range (atomVec v)) : Set E) ∧
    ∀ z : ℂ, graphDet v z = centerXi (I*z) / centerXi 0)

theorem Axis.full (a : Axis m L) [Fact (liftL L).PosSemidef] :
    FullReadout (vec L) := by
  have h := vec_fits a.law
  have ht : Total (vec L) := vec_total
  have hc := vec_cont a.cont
  have hz := vec_lim a.vanish
  have hr := centerXi_tail a.der
  obtain ⟨hs,hu⟩ := mass_bound h ht hc hz hr
  refine ⟨difference_selfAdjoint h ht hc hz,graph_eigen_iff_zeta h ht hc hz hr,
    fun _ hne => projection_mass_zeta h ht hc hz hr hne,?_,hs,hu,?_⟩
  · intro p
    rw [recovered_layers h ht hc hz hr, line_order]
  · intro hl
    exact ⟨atomVec_total h ht hc hz hr (total_of_mass_lower h ht hc hz hr hl),
      a.det₂_of_lower hl⟩

variable {Ω : Type} [Group Ω] [TopologicalSpace Ω] [IsTopologicalGroup Ω]
  [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [IsOpenPosMeasure μ] [IsMulLeftInvariant μ]
  {c : ℕ → Ω}

theorem joint_from_capacity (h : ProductBound μ c) (B : Transform) (a : Axis m L) :
    Joint L :=
  theta_joint a (time_closure h) probe_gram B.columns

theorem end_to_end (h : ProductBound μ c) (B : Transform) (a : Axis m L) :
    Joint L ∧ Spectral L m ∧
    ∃ f : Fact (liftL L).PosSemidef, @FullReadout (@Space L f) _ _ _ (@vec L f) := by
  have hj := joint_from_capacity h B a
  let inst : Fact (liftL L).PosSemidef := ⟨hj.operator a.symm⟩
  exact ⟨hj, a.spectral hj, inst, a.full⟩

#print axioms HPGen.Axis.full
#print axioms HPGen.joint_from_capacity
#print axioms HPGen.end_to_end
end HPGen
