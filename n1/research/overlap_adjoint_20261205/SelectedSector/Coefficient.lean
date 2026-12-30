import SelectedSector.Common

/-! Scalar representation of ground matrix elements on the given
central probability. No new decomposition or pointwise basis. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]

variable (C : Common S F Λ)

abbrev Common.rn (x : H) : Λ → ℂ := actualCommonCentralRNGram C.p C.P (F.vacuum:H) x

theorem Common.integrable (x : H) : Integrable (C.rn x) C.ν :=
  actualCommonCentralRNGram_integrable C.p C.P _ _

theorem Common.read (x : H) (A : Set Λ) (hA : MeasurableSet A) :
    (∫ l in A, C.rn x l ∂C.ν) = ⟪C.p A F.vacuum,x⟫_ℂ := C.pair _ _ A hA

theorem Common.rep (x : H) :
    ∃ c : Lp ℂ 2 C.ν, actualRNScalarGroundMap C.p C.P c = S.cut 0 x ∧
      C.rn x =ᵐ[C.ν] c := by
  obtain ⟨c,hc,hm,_⟩ := actualRNProjectedWord_rankOneGram C.p C.P C.total C.ground
    C.move C.cyclic x
  exact ⟨c,hc,(C.mixed_cut x).trans hm⟩

theorem Common.restricted (x y : H) (A : Set Λ) (hA : MeasurableSet A) :
    (∫ l in A, ⟪C.rn x l,C.rn y l⟫_ℂ ∂C.ν) =
      ⟪C.p A (S.cut 0 x),S.cut 0 y⟫_ℂ := by
  obtain ⟨c,hc,he⟩ := C.rep x
  obtain ⟨d,hd,hf⟩ := C.rep y
  let b := actualRNScalarRestrict C.p C.P c A hA
  have hb : ⇑b =ᵐ[C.ν] A.indicator c := MemLp.coeFn_toLp _
  rw [←hc,←hd,actualRNScalarGround_restrict C.p C.P C.total C.ground C.move C.cyclic c A hA]
  have hi := (actualRNScalarGroundIso C.p C.P).inner_map_map b d
  change ⟪actualRNScalarGroundMap C.p C.P b,actualRNScalarGroundMap C.p C.P d⟫_ℂ = _ at hi
  rw [hi,L2.inner_def,←integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [hb,he,hf] with l h₁ h₂ h₃
  rw [h₁]
  by_cases hl : l ∈ A <;> simp [hl,h₂,h₃]

theorem Common.integrable_inner (x y : H) :
    Integrable (fun l => ⟪C.rn x l,C.rn y l⟫_ℂ) C.ν := by
  obtain ⟨c,_,he⟩ := C.rep x
  obtain ⟨d,_,hf⟩ := C.rep y
  apply (L2.integrable_inner (𝕜:=ℂ) c d).congr
  filter_upwards [he,hf] with l h₁ h₂
  rw [h₁,h₂]

theorem Common.restrict_test (x y : H) (hy : S.cut 0 y = y) (A : Set Λ)
    (hA : MeasurableSet A) :
    (∫ l in A, ⟪C.rn x l,C.rn y l⟫_ℂ ∂C.ν) = ⟪C.p A x,y⟫_ℂ := by
  have hc := actualRNScalarGround_cutComm C.p C.P C.total C.ground C.move A hA
  rw [C.restricted x y A hA,←ContinuousLinearMap.mul_apply,hc.eq,
    ContinuousLinearMap.mul_apply,(S.cut_band 0).hermitian,(S.cut_band 0).idem,hy]

theorem Common.vacuum : C.rn (F.vacuum:H) =ᵐ[C.ν] (fun _ => 1) := by
  letI := C.probability
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (C.integrable _) (integrable_const _)
  intro A hA _
  rw [C.read _ A hA,setIntegral_const]
  have hi := actualCentralProjectionMatrix (C.p A) (C.P.adjoint _ hA)
    (by rw [C.P.meet _ _ hA hA,inter_self]) (F.vacuum:H) (F.vacuum:H)
  conv_rhs at hi => rw [←ContinuousLinearMap.adjoint_inner_left,C.P.adjoint _ hA]
  rw [←hi,inner_self_eq_norm_sq_to_K]
  have hm := actualCommonCenterMeasure_apply C.p C.P A hA
  simp [Measure.real,Common.ν,hm,actualCommonCentralWeight,Complex.real_smul,
    ENNReal.toReal_ofReal (sq_nonneg _)]

theorem Common.scalar (z : ℂ) : C.rn (z • (F.vacuum:H)) =ᵐ[C.ν] (fun _ => z) := by
  letI := C.probability
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (C.integrable _) (integrable_const _)
  intro A hA _
  rw [C.read _ A hA,inner_smul_right,←C.read _ A hA,
    integral_congr_ae (ae_restrict_of_ae C.vacuum),setIntegral_const,setIntegral_const]
  simp [Complex.real_smul,mul_comm]

#print axioms XuGap.SelectedSector.Common.rn
#print axioms XuGap.SelectedSector.Common.integrable
#print axioms XuGap.SelectedSector.Common.read
#print axioms XuGap.SelectedSector.Common.rep
#print axioms XuGap.SelectedSector.Common.restricted
#print axioms XuGap.SelectedSector.Common.integrable_inner
#print axioms XuGap.SelectedSector.Common.restrict_test
#print axioms XuGap.SelectedSector.Common.vacuum
#print axioms XuGap.SelectedSector.Common.scalar
end XuGap.SelectedSector
