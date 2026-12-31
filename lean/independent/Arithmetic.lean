import GlnAssembly

/- Rebuild the real kernel from the integer counting source and Gamma.
All definitions through arithmeticB are independent of the zeta API.
Only the identification and positivity proofs use the assembled library. -/
noncomputable section
open Complex Filter Set HPGen HPGen.Laplace HPGen.Counted
open scoped Topology
namespace HPIndependent

def sourceF (x : ℝ) : ℝ := (completedRead (↑|x|)).re
def sourceM (x : ℝ) : ℝ := deriv sourceF x / sourceF x

def sourceL (x y : ℝ) : ℝ :=
  if x = -y then limUnder (𝓝[≠] x) (fun u : ℝ => (sourceM u + sourceM y)/(u+y))
  else (sourceM x + sourceM y)/(x+y)

def arithmeticB (h : Fact (liftL sourceL).PosSemidef) :=
  letI : Fact (liftL sourceL).PosSemidef := h
  B (vec sourceL)

theorem sourceF_eq : sourceF = centerXiReal := by
  funext x
  have hz : -(1:ℝ)/2 < (↑|x| : ℂ).re := by
    rw [ofReal_re]
    linarith [abs_nonneg x]
  have hc : centerXi (↑|x|) = completedRead (↑|x|) := center_eq hz
  rw [sourceF, ← hc]
  change centerXiReal |x| = centerXiReal x
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, HPGen.Series.even_real]

theorem sourceM_eq : sourceM = xiM := by
  funext x
  rw [sourceM,sourceF_eq,xiM]

theorem sourceL_eq : sourceL = xiL := by
  have ht : Continuous (fun p : ℝ × ℝ => xiL p.1 p.2) := by
    have hF : Continuous centerXiReal :=
      Complex.continuous_re.comp (centerXi_analytic.continuous.comp Complex.continuous_ofReal)
    have hp := (xiJets center_pos).cont 0 0
    rw [(xiJets center_pos).base] at hp
    have hne (p : ℝ × ℝ) : centerXiReal p.1 * centerXiReal p.2 ≠ 0 :=
      (mul_pos (center_pos _) (center_pos _)).ne'
    refine (hp.div ((hF.comp continuous_fst).mul (hF.comp continuous_snd)) hne).congr ?_
    intro p
    exact mul_div_cancel_left₀ _ (hne p)
  have ratio (u y : ℝ) (h : u ≠ -y) :
      (sourceM u + sourceM y)/(u+y) = xiL u y := by
    rw [sourceM_eq, ← xiL_law center_pos, mul_div_cancel_left₀]
    exact fun e => h (eq_neg_of_add_eq_zero_left e)
  funext x y
  unfold sourceL
  split
  · rename_i he
    subst x
    have h1 : Tendsto (fun u => xiL u y) (𝓝[≠] (-y)) (𝓝 (xiL (-y) y)) :=
      ((ht.comp (continuous_id.prodMk (continuous_const (y := y)))).tendsto (-y)).mono_left
        nhdsWithin_le_nhds
    have heq : ∀ᶠ u in 𝓝[≠] (-y), xiL u y = (sourceM u + sourceM y)/(u+y) := by
      filter_upwards [self_mem_nhdsWithin] with u hu using (ratio u y hu).symm
    exact (h1.congr' heq).limUnder_eq
  · exact ratio _ _ ‹_›

/-- The same counted model admits this version of the input kernel. -/
theorem sourceModel :
    ∃ f : Fact (liftL sourceL).PosSemidef,
      letI : Fact (liftL sourceL).PosSemidef := f
      Realization (vec sourceL) ∧ ExactInverse (vec sourceL) ∧ FullSpectrum (vec sourceL) := by
  rw [sourceL_eq]
  obtain ⟨_,_,f,_,hr,_,_,_,hi,hf⟩ := HPGen.Gln.assembled
  exact ⟨f,hr,hi,hf⟩

#print axioms sourceF_eq
#print axioms sourceM_eq
#print axioms sourceL_eq
#print axioms sourceModel
end HPIndependent

