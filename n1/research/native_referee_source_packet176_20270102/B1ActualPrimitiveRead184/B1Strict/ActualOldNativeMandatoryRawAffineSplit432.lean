import ActualOldNativeMandatoryRawActionCore432
import ActualOldNativeInstalledOwnerLikelihood432
/-! Literal original all-channel raw six-row energy and selected
affine square. Full actual live mandatory energy = raw − current
square + mean square. This isolates the Gaussian residual from
the original bare-Haar action without double-counting determinant
or frozen normalization. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualSelectedEnergyRoster851 XuGap.ActualGeneratedMandatorySplit851
 XuGap.ActualEnergyOccurrence851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
variable {F B C K A H De Tag Pr:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype A][Fintype H]
 [Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
theorem actualOldNativeMandatoryLiveEnergySplit432
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ):
    (∑l:(LiveEnergy (F := F) (B := B) (C := C) (K := K) selected),
      energyValue D w selected cur mean l.val)=
      actualOldNativeMandatoryRawAction432 D w-actualOldNativeMandatoryAffineAction432 selected cur+
        actualOldNativeMandatoryAffineAction432 selected mean := by
  classical
  rw [←Finset.sum_subtype (Finset.univ.filter (fun l:EnergyRow H F B C K A=>physicalEnergyLive selected l=true)) (by simp) (energyValue D w selected cur mean),Finset.sum_filter]
  simp only [EnergyRow,Fintype.sum_prod_type,Fintype.sum_sum_type,physicalEnergyLive,energyValue,
    if_true]
  unfold actualOldNativeMandatoryRawAction432 actualOldNativeMandatoryAffineAction432
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]
  have hc:(∑a:A,if selected h a=true then (if selected h a then -(cur h a)^2/2 else 0) else 0)=
      -(∑a:A,if selected h a then (cur h a)^2/2 else 0):=by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    cases hs:selected h a <;> simp [hs] <;> ring
  have hm:(∑a:A,if selected h a=true then (if selected h a then (mean h a)^2/2 else 0) else 0)=
      ∑a:A,if selected h a then (mean h a)^2/2 else 0:=by
    apply Finset.sum_congr rfl
    intro a _
    cases hs:selected h a <;> simp [hs]
  rw [hc,hm]
  simp only [RawRow,Fintype.sum_sum_type]
  ring
theorem actualOldNativeMandatoryAllProductSplit432
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
    (detLog:De→ℂ)(likelihood:Tag→ℝ)(profile:Pr→ℂ):
    (∏l:(PhysicalMandatory (F := F) (B := B) (C := C) (K0 := K) (De := De) (Tag := Tag) (Pr := Pr) selected),
       physicalMandatoryValue D w selected cur mean β detLog likelihood profile l)=
    (Complex.exp (-β*(actualOldNativeMandatoryRawAction432 D w:ℂ))*
      (∏l:Tag,(likelihood l:ℂ))*(∏l:Pr,profile l))*
    Complex.exp (β*((actualOldNativeMandatoryAffineAction432 selected cur-
      actualOldNativeMandatoryAffineAction432 selected mean:ℝ):ℂ))*
    (∏e:De,Complex.exp (detLog e)):=by
  classical
  simp only [PhysicalMandatory,Fintype.prod_sum_type,physicalMandatoryValue,Sum.elim_inl,Sum.elim_inr]
  rw [←Complex.exp_sum,←Finset.mul_sum,←Complex.ofReal_sum,actualOldNativeMandatoryLiveEnergySplit432]
  push_cast
  rw [show -β*((actualOldNativeMandatoryRawAction432 D w:ℂ)-actualOldNativeMandatoryAffineAction432 selected cur+
    actualOldNativeMandatoryAffineAction432 selected mean)=
    -β*actualOldNativeMandatoryRawAction432 D w+
      β*(actualOldNativeMandatoryAffineAction432 selected cur-actualOldNativeMandatoryAffineAction432 selected mean) by ring,
    Complex.exp_add]
  ring
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeMandatoryLiveEnergySplit432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeMandatoryAllProductSplit432
