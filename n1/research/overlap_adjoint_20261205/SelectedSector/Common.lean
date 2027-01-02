import SelectedSector.Words
import XuGap.ActualCommonRNScalarDiagonal
import XuGap.ActualCommonGroundCharge

/-! The same central probability, field core and ground projection
are used before and after restricting to compact words. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]

/-- Input on the common A carrier, prior to selecting a sector. -/
structure Common (S : JointSpectrum H) (F : ContinuumFields S.resolution ι)
    (Λ : Type) [MeasurableSpace Λ] where
  p : Set Λ → H →L[ℂ] H
  P : ActualCentralPVM (F:=F) p
  cyclic : ActualCentralPVMCyclicSimple (F:=F) p
  r : ℕ → List (ActualGroundAtom F)
  dense : Dense (↑(Submodule.span ℂ (range (fun i => value F (r i)))) : Set H)
  ground : S.cut 0 F.vacuum = F.vacuum
  move : Translates S F
  generator : IsTranslationGenerator S 0 (F.susy.P 0)

variable (C : Common S F Λ)

abbrev Common.ν : Measure Λ := actualCommonCenterMeasure C.p C.P

theorem Common.probability : IsProbabilityMeasure C.ν :=
  actualCommonCenterMeasure_probability C.p C.P

include C in
theorem Common.total :
    Dense (↑(F.generated.map S.resolution.smooth.subtype) : Set H) := by
  apply C.dense.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨F.word (words F (C.r i)),Submodule.subset_span ⟨_,rfl⟩,rfl⟩

theorem Common.fixed (A : Set Λ) (hA : MeasurableSet A) :
    S.cut 0 (C.p A F.vacuum) = C.p A F.vacuum :=
  actualCommonGraph_groundImage C.total C.ground C.move (C.p A) (C.P.graph A hA)

theorem Common.pair (u v : H) (A : Set Λ) (hA : MeasurableSet A) :
    (∫ l in A, actualCommonCentralRNGram C.p C.P u v l ∂C.ν) = ⟪C.p A u,v⟫_ℂ := by
  rw [actualCommonCentralRNGram_read C.p C.P C.total C.ground C.move u v A hA,
    actualCentralProjectionMatrix _ (C.P.adjoint A hA) (by rw [C.P.meet _ _ hA hA,inter_self]),
    ← ContinuousLinearMap.adjoint_inner_left,C.P.adjoint _ hA]

theorem Common.mixed_cut (w : H) :
    actualCommonCentralRNGram C.p C.P (F.vacuum:H) w =ᵐ[C.ν]
      actualCommonCentralRNGram C.p C.P (F.vacuum:H) (S.cut 0 w) := by
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (actualCommonCentralRNGram_integrable C.p C.P _ _)
    (actualCommonCentralRNGram_integrable C.p C.P _ _)
  intro A hA _
  rw [C.pair _ _ A hA,C.pair _ _ A hA,← (S.cut_band 0).hermitian,C.fixed A hA]

/-- The scalar mixed reading of an unprojected word already contains
the full squared norm of its true zero-energy component. -/
theorem Common.mixed_norm (w : H) (c : Λ → ℂ)
    (hc : actualCommonCentralRNGram C.p C.P (F.vacuum:H) w =ᵐ[C.ν] c) :
    Integrable (fun l => ‖c l‖^2) C.ν ∧
    (∫ l, ‖c l‖^2 ∂C.ν) = ‖S.cut 0 w‖^2 := by
  obtain ⟨z,_,hm,hd⟩ := actualRNProjectedWord_rankOneGram C.p C.P C.total C.ground
    C.move C.cyclic w
  have he := hc.symm.trans ((C.mixed_cut w).trans hm)
  have ha : actualCommonCentralRN C.p C.P (S.cut 0 w) =ᵐ[C.ν] fun l => ‖c l‖^2 := by
    filter_upwards [he,hd] with l hl hh
    rw [hl,hh]
  refine ⟨(actualCommonCentralRN_integrable C.p C.P _).congr ha,?_⟩
  rw [← integral_congr_ae ha]
  have h := actualCommonCentralRN_read C.p C.P C.total C.ground C.move
    (S.cut 0 w) univ MeasurableSet.univ
  simpa only [Measure.restrict_univ,C.P.one,ContinuousLinearMap.one_apply] using h

include C in
/-- The compressed vacuum sees no exact dotted variation. -/
theorem Common.bar_zero (i : Fin 2) (y : S.resolution.smooth) :
    S.cut 0 (F.susy.bar i y) = 0 := by
  apply ext_inner_left ℂ
  intro x
  let u := (S.input 0).includeBand x
  have hu : S.cut 0 u = u := (S.cut_band 0).idem x
  have hq := (actualCommonGround_charge (F:=F) C.generator.cutoff u hu i).1
  rw [← (S.cut_band 0).hermitian,inner_zero_right]
  change ⟪u,F.susy.bar i y⟫_ℂ = 0
  rw [← F.susy.adj,hq,inner_zero_left]

#print axioms XuGap.SelectedSector.Common
#print axioms XuGap.SelectedSector.Common.ν
#print axioms XuGap.SelectedSector.Common.probability
#print axioms XuGap.SelectedSector.Common.total
#print axioms XuGap.SelectedSector.Common.fixed
#print axioms XuGap.SelectedSector.Common.pair
#print axioms XuGap.SelectedSector.Common.mixed_cut
#print axioms XuGap.SelectedSector.Common.mixed_norm
#print axioms XuGap.SelectedSector.Common.bar_zero
end XuGap.SelectedSector
