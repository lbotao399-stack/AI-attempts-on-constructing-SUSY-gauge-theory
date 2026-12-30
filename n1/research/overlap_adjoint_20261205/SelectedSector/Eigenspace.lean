import SelectedSector.Multiply

/-! Recover the actual ground eigenspaces from the central scalar
reading. No finite-dimensional ground space hypothesis. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]

variable (C : Common S F Λ)

theorem Common.ground_ext (x y : H) (hx : S.cut 0 x = x) (hy : S.cut 0 y = y)
    (h : C.rn x =ᵐ[C.ν] C.rn y) : x = y := by
  obtain ⟨c,hc,he⟩ := C.rep x
  obtain ⟨d,hd,hf⟩ := C.rep y
  have hh : c = d := Lp.ext (he.symm.trans (h.trans hf))
  rw [hh] at hc
  exact (hc.trans hx).symm.trans (hd.trans hy)

theorem Common.restrict (x : H) (A : Set Λ) (hA : MeasurableSet A) :
    C.rn (C.p A x) =ᵐ[C.ν] A.indicator (C.rn x) := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (C.integrable _) ((C.integrable x).indicator hA)
  intro B hB _
  rw [setIntegral_indicator hA,C.read _ B hB,C.read _ (B ∩ A) (hB.inter hA),
    ←ContinuousLinearMap.adjoint_inner_left,C.P.adjoint A hA,
    ←ContinuousLinearMap.mul_apply,C.P.meet _ _ hA hB,inter_comm A B]

theorem Common.scale (x : H) (z : ℂ) :
    C.rn (z • x) =ᵐ[C.ν] fun l => z * C.rn x l := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (C.integrable _) ((C.integrable x).const_mul z)
  intro A hA _
  rw [integral_const_mul,C.read _ A hA,C.read _ A hA,inner_smul_right]

theorem Common.ground_restrict (x : H) (hx : S.cut 0 x = x)
    (A : Set Λ) (hA : MeasurableSet A) : S.cut 0 (C.p A x) = C.p A x := by
  have h := actualRNScalarGround_cutComm C.p C.P C.total C.ground C.move A hA
  rw [←ContinuousLinearMap.mul_apply,←h.eq,ContinuousLinearMap.mul_apply,hx]

theorem Common.eigenspace (i : ι) (a : OriginalRealCompactTest)
    (A : Set Λ) (hA : MeasurableSet A) (z : ℂ)
    (hz : ∀ᵐ l ∂C.ν, l ∈ A → C.rn (single F i a) l = z)
    (x : H) (hx : S.cut 0 x = x) :
    corner F i a (C.p A x) = z • C.p A x := by
  have hc := C.ground_restrict x hx A hA
  apply C.ground_ext _ _ (corner_ground _ _ _) (by rw [map_smul,hc])
  have h : C.rn (corner F i a F.vacuum) =ᵐ[C.ν] C.rn (single F i a) := by
    rw [corner_vacuum C.ground]
    exact (C.mixed_cut _).symm
  filter_upwards [C.multiply _ (C.central i a) _ hc,C.scale (C.p A x) z,
    C.restrict x A hA,h,hz] with l hm hs hr he hl
  rw [hm,hs,he,hr]
  by_cases ha : l ∈ A
  · rw [hl ha]
  · simp [ha]

theorem Common.mass (A : Set Λ) (hA : MeasurableSet A) :
    ‖C.p A F.vacuum‖^2 = C.ν.real A := by
  rw [measureReal_def,Common.ν,actualCommonCenterMeasure_apply _ _ A hA,
    actualCommonCentralWeight,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem Common.orthogonal (A : Set Λ) (hA : MeasurableSet A) (x y : H) :
    ⟪C.p A x,C.p Aᶜ y⟫_ℂ = 0 := by
  rw [←ContinuousLinearMap.adjoint_inner_right,C.P.adjoint _ hA,←ContinuousLinearMap.mul_apply,
    C.P.meet _ _ hA hA.compl,inter_compl_self,C.P.zero,ContinuousLinearMap.zero_apply,
    inner_zero_right]

#print axioms XuGap.SelectedSector.Common.ground_ext
#print axioms XuGap.SelectedSector.Common.restrict
#print axioms XuGap.SelectedSector.Common.scale
#print axioms XuGap.SelectedSector.Common.ground_restrict
#print axioms XuGap.SelectedSector.Common.eigenspace
#print axioms XuGap.SelectedSector.Common.mass
#print axioms XuGap.SelectedSector.Common.orthogonal
end XuGap.SelectedSector
