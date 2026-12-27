import XuGap.HookComponents

/-!
# Reversal of transfer under the Hermitian conjugate
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

def CompactTransfer.reverse (χ : CompactTransfer) : CompactTransfer where
  f k := conj (χ.f (-k))
  smooth := Complex.conjCLE.contDiff.comp (χ.smooth.comp contDiff_neg)
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact
      (IsCompact.image (s := tsupport χ.f) χ.compact continuous_neg)
    intro k hk
    refine ⟨-k,subset_closure ?_,neg_neg _⟩
    change conj (χ.f (-k)) ≠ 0 at hk
    exact fun e => hk (by rw [show χ.f (-k) = 0 from e,map_zero])

theorem CompactTransfer.reverse_away {χ : CompactTransfer} (h : 0 ∉ tsupport χ.f) :
    0 ∉ tsupport χ.reverse.f := by
  have u : tsupport χ.reverse.f ⊆ Neg.neg ⁻¹' tsupport χ.f := by
    apply closure_minimal _ (isClosed_tsupport _ |>.preimage continuous_neg)
    intro k hk
    apply subset_closure
    change conj (χ.f (-k)) ≠ 0 at hk
    exact fun e => hk (by rw [show χ.f (-k) = 0 from e,map_zero])
  exact fun e => h (by simpa using u e)

theorem CompactTransfer.reverse_inverse (χ : CompactTransfer) (x : Momentum) :
    inverseKernel χ.reverse.test x = conj (inverseKernel χ.test x) := by
  simp only [inverseKernel,SchwartzMap.fourierTransformCLE_symm_apply,
    Real.fourierIntegralInv_eq',← integral_conj]
  rw [← integral_neg_eq_self (fun k =>
    Complex.exp ((↑(2*π*⟪k,x⟫_ℝ):ℂ)*Complex.I) • χ.reverse.test k)]
  apply integral_congr_ae
  filter_upwards with k
  have a : χ.reverse.test (-k) = conj (χ.test k) := by
    change conj (χ.f (- -k)) = conj (χ.f k)
    rw [neg_neg]
  simp [a,map_ofNat,← Complex.exp_conj]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} (T : ShellTranslations P Ω)

theorem ShellTranslations.adjoint_read (χ : CompactTransfer) (E s : ℝ)
    (X Y : ℝ → H →L[ℂ] H)
    (h : ∀ x, ContinuousLinearMap.adjoint (T.shift E x (X E)) = T.shift E x (Y E)) :
    ContinuousLinearMap.adjoint (T.read χ.test X E s) = T.read χ.reverse.test Y E s := by
  let L : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
    { toFun := ContinuousLinearMap.adjoint
      map_add' := map_add _
      map_smul' := by
        intro c a
        simp only [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,RingHom.id_apply]
      cont := ContinuousLinearMap.adjoint.continuous }
  change L (∫ x, inverseKernel χ.test x • T.shift E (shellShift (s*E) x) (X E)) =
    ∫ x, inverseKernel χ.reverse.test x • T.shift E (shellShift (s*E) x) (Y E)
  rw [← L.integral_comp_comm ((T.regular E _).integrable _ _)]
  apply integral_congr_ae
  filter_upwards with x
  change ContinuousLinearMap.adjoint (_ • T.shift E _ (X E)) = _
  rw [map_smulₛₗ,h,χ.reverse_inverse]

#print axioms XuGap.CompactTransfer.reverse_away
#print axioms XuGap.CompactTransfer.reverse_inverse
#print axioms XuGap.ShellTranslations.adjoint_read

end XuGap
