import GlnAssembly
noncomputable section
open HPGen HPGen.Counted Complex
namespace SpectrumAudit
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ℝ → E}
theorem uniqueInv {A : E →ₗ.[ℂ] E} {K L : E →L[ℂ] E}
    (hl : ∀ x, ∃ y : A.domain, y.val = K x ∧ A y = x)
    (hr : ∀ y : A.domain, L (A y) = y.val) : K = L := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, h1, h2⟩ := hl x
  exact h1.symm.trans ((hr y).symm.trans (congrArg L h2))

theorem shifted {A : E →ₗ.[ℂ] E} {K : E →L[ℂ] E}
    (hk : IsCompactOperator K)
    (hl : ∀ x, ∃ y : A.domain, y.val = K x ∧ A y = x)
    (hr : ∀ y : A.domain, K (A y) = y.val)
    {z : ℂ} (hu : IsUnit (1 - z • K)) :
    ∃ R : E →L[ℂ] E, IsCompactOperator R ∧
      (∀ x, ∃ y : A.domain, y.val = R x ∧ A y - z • y.val = x) ∧
      (∀ y : A.domain, R (A y - z • y.val) = y.val) := by
  obtain ⟨u, hu⟩ := hu
  let S : E →L[ℂ] E := ↑u⁻¹
  have h1 : (1 - z • K) * S = 1 := by rw [← hu]; exact u.val_inv
  have h2 : S * (1 - z • K) = 1 := by rw [← hu]; exact u.inv_val
  refine ⟨K.comp S, hk.comp_clm S, ?_, ?_⟩
  · intro x
    obtain ⟨y,hv,hy⟩ := hl (S x)
    refine ⟨y,hv,?_⟩
    rw [hy,hv]
    exact congrArg (fun T : E →L[ℂ] E => T x) h1
  · intro y
    have hh : S (A y - z • K (A y)) = A y :=
      congrArg (fun T : E →L[ℂ] E => T (A y)) h2
    rw [hr] at hh
    rw [ContinuousLinearMap.comp_apply, hh, hr]



/-- The inverse of B - z exists as a bounded compact operator at every
non-spectral z, including z = 0. This uses one B for all z. -/
theorem actualResolvent :
    ∃ f : Fact (liftL xiL).PosSemidef,
      letI : Fact (liftL xiL).PosSemidef := f
      let v := vec xiL
      ∀ z : ℂ, ¬ NontrivialZero (1/2 + I*z) →
        ∃ R : Hilb (Index v) →L[ℂ] Hilb (Index v), IsCompactOperator R ∧
          (∀ x, ∃ y : (B v).domain, y.val = R x ∧ B v y - z • y.val = x) ∧
          (∀ y : (B v).domain, R (B v y - z • y.val) = y.val) := by
  obtain ⟨_,_,f,_,_,_,_,_,_,K,hk,_,hl,hr,_,hp⟩ := HPGen.Gln.assembled
  let _ : Fact (liftL xiL).PosSemidef := f
  refine ⟨f, ?_⟩
  intro v z hs
  have h := (hp (1/2 + I*z)).2.1
  have e : -I * (1/2 + I*z - 1/2) = z := by
    rw [add_sub_cancel_left, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  rw [e] at h
  exact shifted hk hl hr (Classical.byContradiction fun hn => hs (h.mpr hn))

#print axioms shifted
#print axioms actualResolvent
end SpectrumAudit

