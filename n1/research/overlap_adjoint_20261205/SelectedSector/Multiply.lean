import SelectedSector.Coefficient
import SelectedSector.Corner

/-! Bounded maps commuting with the original central projections
act by multiplication on the ground space. This is used only for
the actual compact word corner. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]

variable (C : Common S F Λ)
    (X : H →L[ℂ] H) (hX : ∀ A, MeasurableSet A → Commute (C.p A) X)

include hX in
theorem Common.adjoint :
    C.rn (ContinuousLinearMap.adjoint X F.vacuum) =ᵐ[C.ν]
      fun l => conj (C.rn (X F.vacuum) l) := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (C.integrable _)
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp (C.integrable _))
  intro A hA _
  change _ = ∫ l in A, conj (C.rn (X F.vacuum) l) ∂C.ν
  rw [integral_conj,C.read _ A hA,C.read _ A hA,inner_conj_symm,
    ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.mul_apply,←(hX A hA).eq,
    ContinuousLinearMap.mul_apply]
  conv_rhs => rw [←ContinuousLinearMap.adjoint_inner_left,C.P.adjoint _ hA]

include hX in
theorem Common.multiply (y : H) (hy : S.cut 0 y = y) :
    C.rn (X y) =ᵐ[C.ν] fun l => C.rn (X F.vacuum) l * C.rn y l := by
  let x := ContinuousLinearMap.adjoint X F.vacuum
  have he : C.rn (X y) =ᵐ[C.ν] fun l => ⟪C.rn x l,C.rn y l⟫_ℂ := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (C.integrable _) (C.integrable_inner x y)
    intro A hA _
    rw [C.read _ A hA,C.restrict_test x y hy A hA]
    dsimp only [x]
    have hmove (u v : H) : ⟪C.p A u,v⟫_ℂ = ⟪u,C.p A v⟫_ℂ := by
      conv_rhs => rw [←ContinuousLinearMap.adjoint_inner_left,C.P.adjoint _ hA]
    rw [hmove,hmove,ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.mul_apply,
      (hX A hA).eq,ContinuousLinearMap.mul_apply]
  filter_upwards [he,C.adjoint X hX] with l hl hx
  dsimp only [x] at hl
  rw [hl,hx,RCLike.inner_apply',starRingEnd_self_apply]

theorem Common.ordered_square (i : ι) (h : Chiral F i) (a f g : OriginalRealCompactTest)
    (ha : (∫ x, a.val x) = 1) (hf : (∫ x, f.val x) = 1) (hg : (∫ x, g.val x) = 1) :
    C.rn (ordered F i f g) =ᵐ[C.ν] fun l => (C.rn (single F i a) l)^2 := by
  refine (C.mixed_cut _).trans ?_
  rw [h.square C.generator C.ground C.move a f g ha hf hg]
  refine (C.multiply (corner F i a) (C.central i a) _ (corner_ground _ _ _)).trans ?_
  rw [corner_vacuum C.ground]
  filter_upwards [C.mixed_cut (single F i a)] with l hl
  unfold Common.rn
  rw [hl,pow_two]

theorem Common.same_square (i : ι) (h : Chiral F i) (a : OriginalRealCompactTest)
    (ha : (∫ x, a.val x) = 1) (ξ : ℂ)
    (he : S.cut 0 (ordered F i a a) = ξ • (F.vacuum:H)) :
    ∀ᵐ l ∂C.ν, (C.rn (single F i a) l)^2 = ξ := by
  refine (C.ordered_square i h a a a ha ha ha).symm.trans ((C.mixed_cut _).trans ?_)
  rw [he]
  exact C.scalar ξ

#print axioms XuGap.SelectedSector.Common.adjoint
#print axioms XuGap.SelectedSector.Common.multiply
#print axioms XuGap.SelectedSector.Common.ordered_square
#print axioms XuGap.SelectedSector.Common.same_square
end XuGap.SelectedSector
