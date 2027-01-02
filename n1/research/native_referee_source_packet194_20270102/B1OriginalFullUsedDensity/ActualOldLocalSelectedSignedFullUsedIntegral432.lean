import ActualOldNativeJoinedDensityUsedIntegral432
import ActualOldLocalSelectedAssignmentIntegratedSignedFromCovarianceOwners432
import ActualOldNativeLocalPresumPrincipalCovariance432
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
 ActualWickPhysicalKey851 ActualWickGeneratedBase851 ActualRecordPathAssignments851
 ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
 ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open Step17Source.Occupied.Marked MeasureTheory Matrix
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
variable {Y Seed F B C K A H Fr De Tag Pr Out SK I:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [LinearOrder Out][Fintype Out][Fintype SK][Fintype I][DecidableEq I]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable {γ κ χ:Type}[Fintype γ][Fintype κ][Fintype χ]
variable (Used:Finset I)
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Used→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=Used→ℝ) (Out:=Out) (O:=O) (PT:=PT))
local instance b1LocalFullUsedOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (β:ℂ)(ratio:γ→(Used→ℝ)→ℂ)(score:(Used→ℝ)→ℂ)(e:κ×χ↪Used)(R:ℝ)
local notation "cnt"=> (Fintype.card {s:Seed // originalFullSeedOwner851 G.sites G.r s∈Owners}:ℝ)
local notation "Live"=>actualLocalSelectedAssignmentLive432 G V W Owners β ratio score e R
local notation "Payload"=>actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R
local notation "Signed"=>actualLocalSelectedSignedPayload432 G V W Owners β ratio score e R
theorem actualLocalSelectedSignedFullUsedIntegral432
    (Cfull:Matrix I I ℝ)(hCov:Cfull.PosDef)(hβ:0<β.re)(y:ℝ)(hy:0<y)
    (lam:ℝ)(packet:(Used→ℝ)→ℝ)(hmPacket:Measurable packet)
    (hf:∀(a:ActualSelectedSlotAssignment432 W)(out:Finset Out),Measurable (Payload out a))
    (Hprice:ℝ≥0∞)
    (hUsed:let D:=Cfull.submatrix (fun i:Used=>i.val) (fun i:Used=>i.val)
      let f:=fun (out:Finset Out) z=>MagneticGrid.originalJoinedDensity944 (y⁻¹•D⁻¹) β z*
        ((Real.exp (lam*packet z):ℂ)*Signed out z)
      (∀out,Integrable (f out)) ∧ (∑out:Finset Out,ENNReal.ofReal ‖∫z,f out z‖)≤Hprice):
    let F:=fun (out:Finset Out)(z:Used→ℝ)=>((Real.exp (lam*packet z):ℂ)*Signed out z)
    let full:=fun (out:Finset Out)(z:I→ℝ)=>MagneticGrid.originalJoinedDensity944 (y⁻¹•Cfull⁻¹) β z*
      F out (fun i:Used=>z i.val)
    (∀out,Integrable (full out)) ∧ (∑out:Finset Out,ENNReal.ofReal ‖∫z,full out z‖)≤Hprice:=by
  classical
  intro F full
  have hmSigned(out:Finset Out):Measurable (Signed out):=by
    have he:Signed out=fun z=>∑a:ActualSelectedSlotAssignment432 W,Payload out a z:=
      funext (actualLocalSelectedAssignmentSum432 G V W Owners β ratio score e R out)
    rw [he]
    exact Finset.measurable_sum _ (fun a _=>hf a out)
  have hmTilt:Measurable (fun z:Used→ℝ=>((Real.exp (lam*packet z):ℝ):ℂ)):=by fun_prop
  have hmF(out:Finset Out):Measurable (F out):=hmTilt.mul (hmSigned out)
  have h(out:Finset Out):=actualOldNativeJoinedDensityUsedIntegral432 Cfull hCov Used y hy β hβ
    (F out) (hmF out) (hUsed.1 out)
  refine ⟨fun out=>(h out).1,?_⟩
  have he:(∑out:Finset Out,ENNReal.ofReal ‖∫z,full out z‖)=
      ∑out:Finset Out,ENNReal.ofReal ‖∫z,MagneticGrid.originalJoinedDensity944
      (y⁻¹•(Cfull.submatrix (fun i:Used=>i.val) (fun i:Used=>i.val))⁻¹) β z*F out z‖:=by
    apply Finset.sum_congr rfl
    intro out _
    rw [(h out).2]
  rw [he]
  exact hUsed.2
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedSignedFullUsedIntegral432
