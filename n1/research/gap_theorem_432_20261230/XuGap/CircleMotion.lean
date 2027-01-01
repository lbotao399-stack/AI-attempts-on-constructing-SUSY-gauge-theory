import XuGap.RootedGradient

/-!
# From the two-site motions to the input on each real circle

The unfiltered primitive K is fixed before choosing a spinor or
test on the circle. The last two fields of CircleMotion identify
its filtered value and the action of the translation generator.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ → H →L[ℂ] H} {Ω : H} {S : ℝ}
    {A : CompressedSpinor H} {v : ℂ} {w : Momentum}
    {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H}
    {O V : Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ShellTranslations P Ω}

theorem ShellTranslations.derivative (χ : CompactTransfer) (n : Momentum)
    (L : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    {E s : ℝ} (he : 0 < E) (hs : 0 < s) {z : WeylPair}
    (h : ∀ x, HasLineDerivAt ℝ (fun y => T.shift E y (K z E))
      (L (T.shift E x (K z E))) x n) :
    L (T.read χ.test (K z) E s) = T.gradient K z (χ.directional n).test E s := by
  obtain ⟨M,hm⟩ := (T.regular E (K z E)).bdd
  have b : RegularBand (fun x => L (T.shift E x (K z E))) :=
    ⟨L.continuous.comp (T.continuous E _),‖L‖*M,fun x =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hm x) (norm_nonneg _))⟩
  refine Eq.trans ?_ (shell_derivative_eq (T.regular E _) b h (mul_pos hs he)
    (χ.directional_apply n))
  change L (shellRead χ.test (s*E) (fun x => T.shift E x (K z E))) = _
  unfold shellRead
  rw [← L.integral_comp_comm ((T.regular E _).integrable _ _)]
  simp only [map_smul]

end XuGap
