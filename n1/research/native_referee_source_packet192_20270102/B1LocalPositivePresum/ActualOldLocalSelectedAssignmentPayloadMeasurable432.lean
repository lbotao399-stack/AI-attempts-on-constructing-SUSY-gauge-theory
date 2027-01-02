import ActualOldLocalSelectedAssignmentPreSum432
import ActualOldNativeOriginalWickBaseMeasurable432
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851
 ActualGeneratedMandatorySplit851 ActualWickPhysicalKey851 ActualWickGeneratedBase851
 ActualRecordPathAssignments851 ActualSeedOwnerCardinality851 ActualInnerUnionReserve851
open MeasureTheory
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
local instance b1LocalMeasOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)(e:κ×χ↪ι)(R:ℝ)
local notation "rare"=>fun z:ι→ℝ=>∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2
theorem actualLocalSelectedAssignmentPayloadMeasurable432
    (hMandatory:∀l,Measurable (fun z:ι→ℝ=>actualMandatoryValue G V β l z))
    (hFrozen:∀l:Fr,Measurable (fun z:ι→ℝ=>actualFrozenValue V l z))
    (hRatio:∀g,Measurable (ratio g))(hScore:Measurable score)
    (hO:∀i p,Measurable (fun z=>W.openCoeff z i p))
    (hC:∀i j p,Measurable (fun z=>W.pairCoeff z i j p))
    (hS:Measurable W.scalar)(hr:MeasurableSet {z:ι→ℝ|rare z})
    (out:Finset Out)(d:ActualSelectedSlotAssignment432 W):
    Measurable (actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R out d):=by
  classical
  have hOwn:Measurable (actualLocalAssignmentOwnerProduct432 G V Owners β):=by
    unfold actualLocalAssignmentOwnerProduct432
    exact Finset.measurable_fun_prod _ (fun owner _=>
      (Finset.measurable_fun_prod _ (fun l _=>hMandatory l)).mul
        (Finset.measurable_fun_prod _ (fun l _=>hFrozen l)))
  have hRat:Measurable (fun z:ι→ℝ=>∏g,ratio g z):=
    Finset.measurable_fun_prod _ (fun g _=>hRatio g)
  have hTerm:Measurable (fun z:ι→ℝ=>generatedActualPayload (W.openCoeff z)
      (fun i j=>W.pairCoeff z i (W.key j)) W.target W.h out d):=by
    unfold generatedActualPayload
    exact Finset.measurable_fun_sum _ (fun t _=>
      actualOldNativeRecordPathReadMeasurable432 W.openCoeff
        (fun z i j=>W.pairCoeff z i (W.key j)) W.target W.h hO
        (fun i j p=>hC i (W.key j) p) out t d)
  have hBase:Measurable (fun z=>actualClippedWickAssignmentValue432 W rare z out d):=by
    unfold actualClippedWickAssignmentValue432
    exact (hS.mul hTerm).piecewise hr measurable_const
  unfold actualLocalSelectedAssignmentPayload432
  exact ((hOwn.mul hRat).mul hBase).mul hScore
theorem actualLocalAssignmentRareMeasurable432 : MeasurableSet {z:ι→ℝ|rare z}:=by
  classical
  rw [show {z:ι→ℝ|rare z}=(⋂j:κ,{z:ι→ℝ|R^2≤∑a:χ,(z (e (j,a)))^2}) from by ext z; simp]
  exact MeasurableSet.iInter (fun j=>measurableSet_le measurable_const (Finset.measurable_fun_sum _ (fun a _=>(measurable_pi_apply (e (j,a))).pow_const 2)))
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedAssignmentPayloadMeasurable432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalAssignmentRareMeasurable432
