import HPGenMain
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Prod

/-! Split the height morphism using its real section.  Both the compact
probability measure and the arithmetic phases are constructed here. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Classical
namespace HPGen.Bound

variable {G : Type} [CommGroup G] [TopologicalSpace G]

structure HeightSplit (pos : G → ℝ) (sec : ℝ → G) : Prop where
  add : ∀ x y, pos (x*y) = pos x + pos y
  mul : ∀ t u, sec (t+u) = sec t * sec u
  read : ∀ x, pos (sec x) = x
  cont : Continuous pos
  contSec : Continuous sec
  compact : ∀ {s : Set ℝ}, IsCompact s → IsCompact (pos ⁻¹' s)

namespace HeightSplit
variable {pos : G → ℝ} {sec : ℝ → G} (h : HeightSplit pos sec)

include h in
theorem zero : pos 1 = 0 := by simpa using (h.add 1 1).symm

include h in
theorem inv (x : G) : pos x⁻¹ = -pos x := by
  have hi := h.add x⁻¹ x
  rw [inv_mul_cancel, h.zero] at hi
  exact eq_neg_of_add_eq_zero_left hi.symm

include h in
theorem neg (x : ℝ) : sec (-x) = (sec x)⁻¹ := by
  have hz : sec 0 = 1 := by simpa using (h.mul 0 0).symm
  exact eq_inv_of_mul_eq_one_left (by rw [← h.mul, neg_add_cancel, hz])

def kernel : Subgroup G where
  carrier := {x | pos x = 0}
  one_mem' := h.zero
  mul_mem' {x y} hx hy := by
    change pos x = 0 at hx
    change pos y = 0 at hy
    change pos (x*y) = 0
    rw [h.add,hx,hy,zero_add]
  inv_mem' {x} hx := by
    change pos x = 0 at hx
    change pos x⁻¹ = 0
    rw [h.inv,hx,neg_zero]

instance compactKer : CompactSpace h.kernel :=
  isCompact_iff_compactSpace.mp (h.compact (s := {0}) isCompact_singleton)

variable [IsTopologicalGroup G]

def e : (ℝ × h.kernel) ≃ₜ G where
  toFun := fun z => sec z.1 * z.2.val
  invFun := fun x => (pos x, ⟨(sec (pos x))⁻¹ * x, by
    change pos ((sec (pos x))⁻¹ * x) = 0
    rw [h.add,h.inv,h.read,neg_add_cancel]⟩)
  left_inv := by
    rintro ⟨t,b⟩
    have hb : pos b.val = 0 := b.property
    have ht : pos (sec t * b.val) = t := by rw [h.add, h.read, hb, add_zero]
    exact Prod.ext ht (Subtype.ext (show (sec (pos (sec t * b.val)))⁻¹ *
      (sec t * b.val) = b.val by rw [ht,inv_mul_cancel_left]))
  right_inv := by intro x; exact mul_inv_cancel_left _ _
  continuous_toFun := (h.contSec.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk h.cont
    apply Continuous.subtype_mk
    exact (h.contSec.comp h.cont).inv.mul continuous_id

theorem read_e (t : ℝ) (b : h.kernel) : pos (h.e (t,b)) = t := by
  change pos (sec t * b.val) = t
  rw [h.add,h.read,show pos b.val = 0 from b.property,add_zero]

theorem e_mul (t u : ℝ) (a b : h.kernel) :
    h.e (t,a) * h.e (u,b) = h.e (t+u,a*b) := by
  change sec t * a.val * (sec u * b.val) = sec (t+u) * (a.val * b.val)
  rw [h.mul]; ac_rfl

theorem e_div (t u : ℝ) (a b : h.kernel) :
    h.e (t,a) * (h.e (u,b))⁻¹ = h.e (t-u,a*b⁻¹) := by
  change sec t * a.val * (sec u * b.val)⁻¹ = sec (t-u) * (a.val * b.val⁻¹)
  rw [sub_eq_add_neg,h.mul,h.neg,mul_inv_rev]; ac_rfl

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]

def fibre : Measure h.kernel :=
  haarMeasure (⟨⟨univ,isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts h.kernel)

instance prob : IsProbabilityMeasure h.fibre := ⟨haarMeasure_self⟩
instance haar : IsHaarMeasure h.fibre := isHaarMeasure_haarMeasure _

variable {M : Measure G} [IsMulLeftInvariant M]

omit [T2Space G] in
theorem split_measure (hM : MeasurePreserving pos M volume) :
    MeasurePreserving h.e (volume.prod h.fibre) M := by
  let N := (volume.prod h.fibre).map h.e
  have hn : MeasurePreserving pos N volume := by
    refine ⟨h.cont.measurable, ?_⟩
    unfold N
    rw [Measure.map_map h.cont.measurable h.e.measurable]
    have he : pos ∘ h.e = Prod.fst := funext fun x => h.read_e x.1 x.2
    rw [he]
    exact measurePreserving_fst.map_eq
  have hnInv : IsMulLeftInvariant N := by
    constructor
    intro g
    obtain ⟨⟨t,b⟩,rfl⟩ := h.e.surjective g
    let f := Prod.map (fun s : ℝ => t+s) (fun a : h.kernel => b*a)
    have hf : MeasurePreserving f (volume.prod h.fibre) (volume.prod h.fibre) :=
      (measurePreserving_add_left volume t).prod (measurePreserving_mul_left h.fibre b)
    unfold N
    rw [Measure.map_map (show Measurable (fun x => h.e (t,b) * x) by fun_prop) h.e.measurable,
      show (fun x => h.e (t,b) * x) ∘ h.e = h.e ∘ f from
        funext fun x => h.e_mul t x.1 b x.2, ← Measure.map_map h.e.measurable hf.measurable,
      hf.map_eq]
  let K : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨pos ⁻¹' Icc 0 1,h.compact isCompact_Icc⟩, sec (1/2),
      interior_maximal (preimage_mono Ioo_subset_Icc_self)
        (isOpen_Ioo.preimage h.cont) (by simp [h.read]; norm_num)⟩
  have := hn.sigmaFinite
  have := hM.sigmaFinite
  refine ⟨h.e.measurable, ?_⟩
  change N = M
  rw [haarMeasure_unique N K,haarMeasure_unique M K]
  have eq : N K = M K := (hn.measure_preimage measurableSet_Icc.nullMeasurableSet).trans
    (hM.measure_preimage measurableSet_Icc.nullMeasurableSet).symm
  rw [eq]


variable {V : Type} {pn : V → ℕ} {p : V → G}

def phases (p : V → G) (pl : V ≃ {n : ℕ // n.Prime}) (n : ℕ) : h.kernel :=
  if hn : n.Prime then (h.e.symm (p (pl.symm ⟨n,hn⟩))).2 else 1

def coordinates (hM : MeasurePreserving pos M volume)
    (pl : V ≃ {n : ℕ // n.Prime}) (hnorm : ∀ v, pn v = (pl v).val)
    (hp : ∀ v, pos (p v) = Real.log (pn v)) : Coordinates M h.fibre pos pn p where
  e := h.e
  preserve := h.split_measure hM
  read := h.read_e
  char := h.e_div
  places := pl
  norm := hnorm
  phase := h.phases p pl
  identify v := by
    have hr : Real.log (pn v) = (h.e.symm (p v)).1 := (hp v).symm
    rw [hr, hnorm, phases, dite_eq_left (pl v).property, Subtype.coe_eta, pl.symm_apply_apply]
    exact (h.e.apply_symm_apply (p v)).symm

#print axioms split_measure
#print axioms coordinates
end HeightSplit
end HPGen.Bound

