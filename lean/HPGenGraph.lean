import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.NormNum

noncomputable section
open Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace HPGen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The graph generators for the operator with the real difference domain. -/
def edge (v : ℝ → E) (x y : ℝ) : E × E :=
  (v x - v y, (-I) • ((x : ℂ) • v x - (y : ℂ) • v y))

def G (v : ℝ → E) : Submodule ℂ (E × E) :=
  (Submodule.span ℂ {p | ∃ x y, p = edge v x y}).topologicalClosure

variable {v : ℝ → E} {m : ℝ → ℂ}

theorem edge_mem (v : ℝ → E) (x y : ℝ) : edge v x y ∈ G v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, y, rfl⟩)

def Fits (v : ℝ → E) (m : ℝ → ℂ) : Prop :=
  ∀ x y : ℝ, ((x : ℂ) + y) * ⟪v x, v y⟫_ℂ = m x + m y

theorem symEdge (h : Fits v m) (x y z w : ℝ) :
    ⟪(edge v x y).2, (edge v z w).1⟫_ℂ = ⟪(edge v x y).1, (edge v z w).2⟫_ℂ := by
  simp only [edge, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    map_neg, conj_I, conj_ofReal]
  linear_combination I * (h x z - h x w - h y z + h y w)

theorem onGraph {w : E × E}
    (hw : ∀ x y, ⟪(edge v x y).2, w.1⟫_ℂ = ⟪(edge v x y).1, w.2⟫_ℂ)
    {p : E × E} (hp : p ∈ G v) : ⟪p.2, w.1⟫_ℂ = ⟪p.1, w.2⟫_ℂ := by
  let S : Set (E × E) := {u | ⟪u.2, w.1⟫_ℂ = ⟪u.1, w.2⟫_ℂ}
  have hc : IsClosed S := isClosed_eq (continuous_snd.inner continuous_const)
    (continuous_fst.inner continuous_const)
  refine closure_minimal (s := (Submodule.span ℂ {p | ∃ x y, p = edge v x y} : Set (E × E)))
    ?_ hc hp
  intro z hz
  change ⟪z.2, w.1⟫_ℂ = ⟪z.1, w.2⟫_ℂ
  induction hz using Submodule.span_induction with
  | mem p hp => obtain ⟨x,y,rfl⟩ := hp; exact hw x y
  | zero => simp
  | add a b _ _ ha hb => simp only [Prod.snd_add, Prod.fst_add, inner_add_left, ha, hb]
  | smul c a _ ha =>
    change ⟪c • a.2, w.1⟫_ℂ = ⟪c • a.1, w.2⟫_ℂ
    rw [inner_smul_left, inner_smul_left, ha]

theorem symGraph (h : Fits v m) {p q : E × E} (hp : p ∈ G v) (hq : q ∈ G v) :
    ⟪p.2, q.1⟫_ℂ = ⟪p.1, q.2⟫_ℂ := by
  apply onGraph _ hp
  intro x y
  have e := onGraph (w := edge v x y) (fun z w => symEdge h z w x y) hq
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) e.symm

def Total (v : ℝ → E) : Prop := Dense (Submodule.span ℂ (Set.range v) : Set E)

theorem dense_dom (ht : Total v) (hz : Tendsto v atTop (𝓝 0)) :
    Dense ((G v).toLinearPMap.domain : Set E) := by
  let M := (G v).toLinearPMap.domain
  have aux : Submodule.span ℂ (Set.range v) ≤ M.topologicalClosure := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,rfl⟩
    have hh : Tendsto (fun y => v x - v y) atTop (𝓝 (v x)) := by
      simpa using (tendsto_const_nhds (x := v x)).sub hz
    apply M.isClosed_topologicalClosure.mem_of_tendsto hh
    exact Eventually.of_forall (fun y =>
      M.le_topologicalClosure ⟨edge v x y, edge_mem v x y, rfl⟩)
  exact fun z => (Submodule.topologicalClosure_minimal _ aux
    M.isClosed_topologicalClosure : (Submodule.span ℂ (Set.range v)).topologicalClosure ≤
      M.topologicalClosure) (ht z)

theorem total_test (ht : Total v) (hc : Continuous v) (a : ℝ) {z : E}
    (h : ∀ y : ℝ, y ≠ a → ⟪v y,z⟫_ℂ = 0) : z = 0 := by
  have ha : ⟪v a,z⟫_ℂ = 0 := by
    have hl : Tendsto (fun y => ⟪v y,z⟫_ℂ) (𝓝[≠] a) (𝓝 ⟪v a,z⟫_ℂ) :=
      ((hc.inner continuous_const).tendsto a).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr'
      (Filter.mem_of_superset self_mem_nhdsWithin fun _ hy => (h _ hy).symm))
  apply Dense.eq_zero_of_inner_right ℂ ht
  intro t hmem
  induction hmem using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨y,rfl⟩ := hp
    by_cases hy : y = a
    · exact hy.symm ▸ ha
    · exact h y hy
  | zero => simp
  | add p q _ _ hp hq => rw [inner_add_left, hp, hq, add_zero]
  | smul c p _ hp => rw [inner_smul_left, hp, mul_zero]

theorem both_zero (ht : Total v) (hc : Continuous v) {u : E × E}
    (had : u ∈ (G v).adjoint)
    (ho : ∀ p ∈ G v, ⟪p.1,u.1⟫_ℂ + ⟪p.2,u.2⟫_ℂ = 0) : u = 0 := by
  have orth (p : E × E) (hp : p ∈ G v) : ⟪p.2,u.1⟫_ℂ = ⟪p.1,u.2⟫_ℂ :=
    sub_eq_zero.mp ((Submodule.mem_adjoint_iff _ _).mp had p.1 p.2 hp)
  have h1 : u.1 + I • u.2 = 0 := by
    apply total_test ht hc (-1)
    intro t ht'
    let p := edge v (-1) t
    have hp := edge_mem v (-1) t
    have h : ⟪p.1 + I • p.2,u.1 + I • u.2⟫_ℂ = 0 := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_I, orth p hp, neg_mul, mul_add]
      linear_combination ho p hp - ⟪p.2,u.2⟫_ℂ * Complex.I_sq
    have he : p.1 + I • p.2 = (((-1 : ℝ) : ℂ) - t) • v t := by
      simp only [p, edge, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, ofReal_neg, ofReal_one]
      simp only [neg_smul, sub_smul, one_smul]
      abel
    rw [he, inner_smul_left] at h
    have hh : ((-1 : ℝ) : ℂ) - t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm ht'))
    exact (mul_eq_zero.mp h).resolve_left (by simpa using hh)
  have h2 : u.1 - I • u.2 = 0 := by
    apply total_test ht hc 1
    intro t ht'
    let p := edge v 1 t
    have hp := edge_mem v 1 t
    have h : ⟪p.1 - I • p.2,u.1 - I • u.2⟫_ℂ = 0 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_I, orth p hp, neg_mul, mul_sub]
      linear_combination ho p hp - ⟪p.2,u.2⟫_ℂ * Complex.I_sq
    have he : p.1 - I • p.2 = ((t : ℂ) - (1 : ℝ)) • v t := by
      simp only [p, edge, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, ofReal_one, sub_smul]
      abel
    rw [he, inner_smul_left] at h
    have hh : (t : ℂ) - (1 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ht')
    exact (mul_eq_zero.mp h).resolve_left (by simpa using hh)
  have he := sub_eq_zero.mp h2
  rw [he, ← two_smul ℂ] at h1
  have hu := (smul_eq_zero.mp h1).resolve_left (by norm_num)
  exact Prod.ext (he.trans hu) ((smul_eq_zero.mp hu).resolve_left Complex.I_ne_zero)

theorem G_le_adjoint (h : Fits v m) : G v ≤ (G v).adjoint := by
  intro p hp
  rw [Submodule.mem_adjoint_iff]
  exact fun _ _ hq => sub_eq_zero.mpr (symGraph h hq hp)

variable [CompleteSpace E]

theorem graph_maximal (h : Fits v m) (ht : Total v) (hc : Continuous v) :
    (G v).adjoint = G v := by
  refine le_antisymm ?_ (G_le_adjoint h)
  intro p hp
  let L := (WithLp.linearEquiv 2 ℂ (E × E)).toLinearMap
  let S := (G v).comap L
  have hs : IsClosed (S : Set (WithLp 2 (E × E))) :=
    (Submodule.isClosed_topologicalClosure _).preimage (WithLp.prod_continuous_ofLp 2 E E)
  let _ : CompleteSpace S := hs.isComplete.completeSpace_coe
  obtain ⟨y,hy,z,hz,hsum⟩ :=
    Submodule.exists_add_mem_mem_orthogonal (K := S) (WithLp.toLp 2 p)
  have hh : p = L y + L z := by
    have tmp := congrArg L hsum
    rw [map_add] at tmp
    exact tmp
  have hy' : L y ∈ G v := hy
  have hz' : L z ∈ (G v).adjoint := by
    rw [hh] at hp
    exact ((G v).adjoint.add_mem_iff_right (G_le_adjoint h hy')).mp hp
  have zero : L z = 0 := by
    apply both_zero ht hc hz'
    intro q hq
    exact (S.mem_orthogonal z).mp hz (WithLp.toLp 2 q) hq
  rwa [hh, zero, add_zero]

omit [CompleteSpace E] in
theorem graph_exact (h : Fits v m) (ht : Total v) (hz : Tendsto v atTop (𝓝 0)) :
    (G v).toLinearPMap.graph = G v := by
  apply Submodule.toLinearPMap_graph_eq
  intro x hx hx0
  apply Dense.eq_zero_of_inner_right ℂ (dense_dom ht hz)
  rintro _ ⟨p,hp,rfl⟩
  change ⟪p.1, x.2⟫_ℂ = 0
  rw [← symGraph h hp hx, hx0, inner_zero_right]

/-- The closure of the real difference graph is a self-adjoint operator. -/
theorem difference_selfAdjoint (h : Fits v m) (ht : Total v)
    (hc : Continuous v) (hz : Tendsto v atTop (𝓝 0)) :
    IsSelfAdjoint (G v).toLinearPMap := by
  rw [LinearPMap.isSelfAdjoint_def]
  apply LinearPMap.eq_of_eq_graph
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (dense_dom ht hz),
    graph_exact h ht hz, graph_maximal h ht hc]

omit [CompleteSpace E] in
/-- The real resolvent equation and its scalar readout on the cyclic vector.
Mathlib takes inner products linear in the second argument. -/
theorem real_readout (h : Fits v m) (ht : Total v) (hz : Tendsto v atTop (𝓝 0))
    (hm : m 0 = 0) (x : ℝ) (hx : x ≠ 0) :
    ∃ p ∈ (G v).toLinearPMap.graph, (x : ℂ) • p.1 - I • p.2 = v 0 ∧
      ⟪v 0, p.1⟫_ℂ = ⟪v 0,v 0⟫_ℂ / (x : ℂ) - m x / (x : ℂ)^2 := by
  have hn : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [graph_exact h ht hz]
  refine ⟨(x : ℂ)⁻¹ • edge v 0 x, (G v).smul_mem _ (edge_mem _ _ _), ?_, ?_⟩
  · change (x : ℂ) • ((x : ℂ)⁻¹ • (v 0 - v x)) -
      I • ((x : ℂ)⁻¹ • ((-I) • (((0 : ℝ) : ℂ) • v 0 - (x : ℂ) • v x))) = _
    rw [smul_inv_smul₀ hn, ofReal_zero, zero_smul, zero_sub, neg_smul, smul_neg I _, neg_neg,
      smul_comm I (x : ℂ), inv_smul_smul₀ hn, smul_smul, I_mul_I, neg_one_smul]
    abel
  · have he := h 0 x
    simp only [ofReal_zero, zero_add, hm] at he
    change ⟪v 0, (x : ℂ)⁻¹ • (v 0 - v x)⟫_ℂ = _
    rw [inner_smul_right, inner_sub_right, ← he]
    field_simp

#print axioms HPGen.difference_selfAdjoint
#print axioms HPGen.real_readout
end HPGen
