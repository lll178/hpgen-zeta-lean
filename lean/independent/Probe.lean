import GlnAssembly

/- Downstream probes, never imported by the audited theorem. -/
noncomputable section
open Complex HPGen HPGen.Bound HPGen.Moment HPGen.Laplace HPGen.Counted

namespace HPIndependent

/-- Verify the literal Mathlib proposition. -/
theorem projection : _root_.RiemannHypothesis := by
  obtain ⟨_, _, _, _, hz⟩ := HPGen.Gln.assembled.2.1
  exact hz

/-- Reconstruct the argument without calling the assembly, its spectral
projection, the counted operator, or the upstream RH corollary. -/
theorem viaGram : _root_.RiemannHypothesis := by
  have hq := (HPGen.Gln.actualClosure (GaussianFoundations.Join.weilBound ℚ)).1
  let a := axisFromClosure hq
  have hj := theta_joint a hq probe_gram physical.columns
  let _ : Fact (liftL xiL).PosSemidef := ⟨hj.operator a.symm⟩
  exact zeta_critical_all (vec_fits a.law) vec_total (vec_cont a.cont)
    (vec_lim a.vanish) (centerXi_tail a.der)

/-- No inference from finrank = 0 is required. -/
theorem blockFinite {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℝ → E) (t : ℝ) : FiniteDimensional ℂ (block v t) := by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · let p : PosTime := ⟨-t, neg_pos.mpr ht⟩
    have he : t = signed p false := by simp [signed, p]
    rw [he]
    exact FiniteDimensional.of_injective _ (eval_bij v p false).injective
  · have hb : block v 0 = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      exact lp.ext (funext fun i => hx i (height_ne i))
    rw [hb]
    infer_instance
  · let p : PosTime := ⟨t,ht⟩
    exact FiniteDimensional.of_injective _ (eval_bij v p true).injective

/-- The two inverse identities determine the same inverse. -/
theorem inverseUnique {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℝ → E) {K J : Hilb (Index v) →L[ℂ] Hilb (Index v)}
    (hK : ∀ x, ∃ y : (B v).domain, y.val = K x ∧ B v y = x)
    (hJ : ∀ y : (B v).domain, J (B v y) = y.val) : K = J := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y,hy,h⟩ := hK x
  exact hy.symm.trans ((hJ y).symm.trans (congrArg J h))

/-- All nontrivial zeros are counted on one fixed graph of B. -/
theorem allZerosCounted :
    ∃ f : Fact (liftL xiL).PosSemidef,
      letI : Fact (liftL xiL).PosSemidef := f
      let v := vec xiL
      IsSelfAdjoint (B v) ∧
      ∀ s : ℂ, NontrivialZero s →
        FiniteDimensional ℂ (block v s.im) ∧
        Module.finrank ℂ (block v s.im) = analyticOrderNatAt riemannZeta s ∧
        ∀ x : Hilb (Index v), x ∈ block v s.im ↔
          ∃ h : x ∈ (B v).domain, B v ⟨x,h⟩ = (-I * (s - 1/2)) • x := by
  obtain ⟨_,_,f,_,hr,_⟩ := HPGen.Gln.assembled
  let _ : Fact (liftL xiL).PosSemidef := f
  refine ⟨f, hr.1, ?_⟩
  intro s hs
  have h := projection s hs.1 hs.2.1 hs.2.2
  have he : (1/2 : ℂ) + (s.im : ℂ)*I = s := by
    apply Complex.ext <;> simp [h]
  have hz : -I * (s - 1/2) = (s.im : ℂ) := by
    apply Complex.ext <;> simp [h]
  refine ⟨blockFinite _ _, (hr.2.1 s.im).trans (congrArg (analyticOrderNatAt riemannZeta) he), ?_⟩
  rw [hz]
  exact hr.2.2.1 s.im

#print axioms projection
#print axioms viaGram
#print axioms blockFinite
#print axioms inverseUnique
#print axioms allZerosCounted
end HPIndependent

