import HPGenLayers
import HPGenChain
import HPGenResidue

/-! The determinant is defined from real frequencies and the boundary
values of the same closed graph. The remaining spectral input is stated
as an atomic measure expansion, with no zero set in its signature. -/
noncomputable section
open Complex Filter Topology Set
open scoped InnerProductSpace
namespace HPGen
open Layers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : ℝ → E} {m : ℝ → ℂ}

abbrev PosTime := {t : ℝ // 0 < t}

def wt (v : ℝ → E) (p : PosTime) : ℝ := readoutMass v p.val

def graphDet (v : ℝ → E) := det₂ (fun p : PosTime => p.val) (wt v)

structure Atomic (v : ℝ → E) : Prop where
  total : HasSum (wt v) (‖v 0‖^2 / 2)
  expand : ∀ x : ℝ, 0 < x → HasSum (fun p : PosTime =>
    pairEntry p.val (wt v p) x) (graphReadout v x)

theorem recovered_layers (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x) (p : PosTime) :
    count p.val (wt v p) = analyticOrderNatAt centerXi (p.val * I) :=
  recover p.property (readoutMass_eq h ht hc hz hr p.property.ne')

theorem graph_determinant (h : Fits v m) (ht : Total v) (hc : Continuous v)
    (hz : Tendsto v atTop (𝓝 0))
    (hr : ∀ x : ℝ, 1/2 < x → deriv centerXi x = m x * centerXi x)
    (h0 : centerXi 0 ≠ 0) (ha : Atomic v) (z : ℂ) :
    graphDet v z = centerXi (I*z) / centerXi 0 := by
  let t (p : PosTime) := p.val
  let n (p : PosTime) := analyticOrderNatAt centerXi (p.val * I)
  have hp (p : PosTime) : 0 < t p := p.property
  have hw (p : PosTime) : wt v p = n p / (t p)^2 :=
    readoutMass_eq h ht hc hz hr p.property.ne'
  have hs := ha.total.summable
  have hd := entire hp hw hs
  have hd0 : D t (wt v) 0 ≠ 0 := by simp [D,term]
  have hF := analyticOnNhd_univ_iff_differentiable.mp centerXi_analytic
  refine identify hp hw hs hF h0 ?_ z
  have ht0 : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ofReal_ne_zero.mpr (ne_of_gt hx)
  have ht1 : Tendsto ofReal (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := ht0.mono_right nhdsWithin_le_nhds
  have hne := hd.continuous.continuousAt.eventually_ne hd0
  have hfr : ∃ᶠ x in 𝓝[≠] (0:ℂ), logDeriv centerXi x = logDeriv (D t (wt v)) x := by
    apply ht0.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin, ht1.eventually hne] with x hx hdx
    have hx0 : 0 < x := hx
    rw [xi_log_readout h ht hc hz hr (by exact hx0)]
    have hsum := ((Complex.hasSum_ofReal.mpr ha.total).mul_left (2*(x:ℂ))).sub
      ((ha.expand x hx0).mul_left ((x:ℂ)^2))
    have he : graphCoeff v x =
        2*(x:ℂ)*Complex.ofReal (‖v 0‖^2/2) - (x:ℂ)^2 * graphReadout v x := by
      rw [graphCoeff,inner_self_eq_norm_sq_to_K,ofReal_div,ofReal_pow,ofReal_ofNat]
      change (↑‖v 0‖ : ℂ)^2 * (x : ℂ) - (x:ℂ)^2 * graphReadout v x = _
      ring
    rw [he]
    apply HasSum.unique _ (log_product hp hw hs x hdx)
    refine hsum.congr_fun fun i => ?_
    symm
    apply atom_identity (hp i) (hw i)
    intro _
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add]
    exact ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)).ne'
  have ha1 := centerXi_analytic 0 (mem_univ _)
  have ha2 := hd.differentiableOn.analyticOnNhd isOpen_univ 0 (mem_univ _)
  have hcomp : ∀ᶠ x in 𝓝 (0:ℂ), logDeriv centerXi x = logDeriv (D t (wt v)) x :=
    ((ha1.deriv.div ha1 h0).frequently_eq_iff_eventually_eq (ha2.deriv.div ha2 hd0)).mp hfr
  filter_upwards [hcomp,hne] with x hx hdx
  rw [hx]
  exact log_product hp hw hs x hdx

theorem Axis.det₂ {m : ℝ → ℝ} {L : ℝ → ℝ → ℝ} [Fact (liftL L).PosSemidef]
    (a : Axis m L) (ha : Atomic (vec L)) (z : ℂ) :
    graphDet (vec L) z = centerXi (I*z) / centerXi 0 := by
  have h0 := Complex.ofReal_ne_zero.mpr (a.pos 0).ne'
  rw [centerXiReal_cast, ofReal_zero] at h0
  exact graph_determinant (vec_fits a.law) vec_total (vec_cont a.cont) (vec_lim a.vanish)
    (centerXi_tail a.der) h0 ha z

#print axioms HPGen.recovered_layers
#print axioms HPGen.graph_determinant
#print axioms HPGen.Axis.det₂
end HPGen
