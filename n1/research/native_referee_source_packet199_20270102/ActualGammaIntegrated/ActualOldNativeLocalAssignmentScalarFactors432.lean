import ActualOldLocalSelectedAssignmentPreSum432
import ActualOldNativeWickAssignmentScalarProduct432
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
 ActualGeneratedMandatorySplit851 ActualWickPhysicalKey851 ActualWickGeneratedBase851
 ActualRecordPathAssignments851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
 ActualSignedWickAssignmentRead851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable {Y Seed F B C K A H Fr De Tag Pr γ ι κ χ Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ][LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))
local instance b7ScalarOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))

def actualOldNativeRareRowFactor432 (e:κ×χ↪ι)(R:ℝ)(j:κ)(z:ι→ℝ):ℂ:=
  if R^2≤∑k:χ,(z (e (j,k)))^2 then 1 else 0

theorem actualOldNativeRareRowProduct432 (e:κ×χ↪ι)(R:ℝ)(z:ι→ℝ):
    (∏j:κ,actualOldNativeRareRowFactor432 e R j z)=
      if ∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2 then 1 else 0:=by
  classical
  by_cases h:∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2
  · simp [actualOldNativeRareRowFactor432,h]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨j,hj⟩:=h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [actualOldNativeRareRowFactor432,not_le.mpr hj]

theorem actualOldNativeLocalAssignmentScalarFactors432
    (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(out:Finset Out)(d:ActualSelectedSlotAssignment432 W)(z:ι→ℝ):
    actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R out d z=
      actualOldNativeWickStaticAssignmentSign432 W.target out d *
      actualLocalAssignmentOwnerProduct432 G V Owners β z *
      (∏g,ratio g z) * (∏j,actualOldNativeRareRowFactor432 e R j z) *
      W.scalar z *
      (∏i,actualAssignedCoeff (W.openCoeff z) (fun i j=>W.pairCoeff z i (W.key j)) W.h i (d i)) *
      score z:=by
  classical
  unfold actualLocalSelectedAssignmentPayload432 actualClippedWickAssignmentValue432
  rw [actualOldNativeRareRowProduct432]
  by_cases h:∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2
  · rw [if_pos h,if_pos h,actualOldNativeWickAssignmentScalarProduct432]
    ring
  · simp [h]
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeRareRowProduct432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeLocalAssignmentScalarFactors432
