import XuGap.HookReality

/-!
# Transposing the Pauli symbol and reflecting the Fourier test
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

def pauliFlip : Momentum ≃ₗᵢ[ℝ] Momentum :=
  (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 4) (1:ℝ)})ᗮ.reflection

theorem pauliFlip_twice (k : Momentum) : pauliFlip (pauliFlip k) = k :=
  Submodule.reflection_reflection _ _

theorem pauliFlip_axis (k : Momentum) (i : Fin 4) :
    pauliFlip k i = if i = 2 then -k i else k i := by
  rw [pauliFlip,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  fin_cases i <;> simp [EuclideanSpace.norm_single,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right,EuclideanSpace.single_apply]
  ring

theorem pauliFlip_symbol (k : Momentum) (u z : WeylPair) :
    spinSymbol (pauliFlip k) u z = spinSymbol k z u := by
  simp [spinSymbol,pauliFlip_axis]
  ring

def CompactTransfer.reflect (χ : CompactTransfer) : CompactTransfer where
  f k := χ.f (pauliFlip k)
  smooth := χ.smooth.comp pauliFlip.toContinuousLinearEquiv.contDiff
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact
      (IsCompact.image (s := tsupport χ.f) χ.compact pauliFlip.continuous)
    intro k hk
    exact ⟨pauliFlip k,subset_closure (show χ.f (pauliFlip k) ≠ 0 from hk),
      pauliFlip_twice k⟩

theorem CompactTransfer.reflect_away {χ : CompactTransfer} (h : 0 ∉ tsupport χ.f) :
    0 ∉ tsupport χ.reflect.f := by
  have u : tsupport χ.reflect.f ⊆ pauliFlip ⁻¹' tsupport χ.f := by
    apply closure_minimal _ (isClosed_tsupport _ |>.preimage pauliFlip.continuous)
    exact fun _ e => subset_closure e
  exact fun e => h (by simpa using u e)

theorem CompactTransfer.reflect_inverse (χ : CompactTransfer) (x : Momentum) :
    inverseKernel χ.reflect.test x = inverseKernel χ.test (pauliFlip x) := by
  simp only [inverseKernel,SchwartzMap.fourierTransformCLE_symm_apply,
    Real.fourierIntegralInv_eq_fourierIntegral_neg]
  change 𝓕 (⇑χ.test ∘ pauliFlip) (-x) = 𝓕 (⇑χ.test) (-pauliFlip x)
  rw [Real.fourierIntegral_comp_linearIsometry,map_neg]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} (T : ShellTranslations P Ω)

def ShellTranslations.reflect : ShellTranslations P Ω where
  shift E x := T.shift E (pauliFlip x)
  continuous E A := (T.continuous E A).comp pauliFlip.continuous
  norm E x := T.norm E (pauliFlip x)
  vacuum E x := T.vacuum E (pauliFlip x)

theorem ShellTranslations.reflect_read (χ : CompactTransfer) :
    T.reflect.read χ.reflect.test = T.read χ.test := by
  apply LinearMap.ext
  intro A
  funext E s
  change (∫ x, inverseKernel χ.reflect.test x •
    T.shift E (pauliFlip (shellShift (s*E) x)) (A E)) =
    ∫ x, inverseKernel χ.test x • T.shift E (shellShift (s*E) x) (A E)
  rw [← pauliFlip.measurePreserving.integral_comp pauliFlip.toHomeomorph.measurableEmbedding
    (fun x => inverseKernel χ.test x • T.shift E (shellShift (s*E) x) (A E))]
  simp only [CompactTransfer.reflect_inverse,shellShift_apply,map_smul]

#print axioms XuGap.pauliFlip_twice
#print axioms XuGap.pauliFlip_axis
#print axioms XuGap.pauliFlip_symbol
#print axioms XuGap.CompactTransfer.reflect_away
#print axioms XuGap.CompactTransfer.reflect_inverse
#print axioms XuGap.ShellTranslations.reflect_read

end XuGap
