import ActualOldPostWordKernel432
import ActualOldLocalSelectedAssignmentIntegratedFullSignedFromCovarianceOwners432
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
local instance b1LocalPostUsedOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (β:ℂ)(ratio:γ→(Used→ℝ)→ℂ)(score:(Used→ℝ)→ℂ)(e:κ×χ↪Used)(R:ℝ)
local notation "cnt"=> (Fintype.card {s:Seed // originalFullSeedOwner851 G.sites G.r s∈Owners}:ℝ)
local notation "Live"=>actualLocalSelectedAssignmentLive432 G V W Owners β ratio score e R
local notation "Payload"=>actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R
open ActualExteriorCoefficientRead851
local notation "Signed"=>actualLocalSelectedSignedPayload432 G V W Owners β ratio score e R

def actualLocalSelectedPostSignedPayload432 (word:List Out)(out:Finset Out)(z:Used→ℝ):ℂ:=
  ∑src:Finset Out,actualPostWordKernel432 word out src*Signed src z

theorem actualLocalSelectedPostFullIntegratedPrice432
    (Cfull:Matrix I I ℝ)(y:ℝ)(lam:ℝ)(packet:(Used→ℝ)→ℝ)(word:List Out)
    (Hprice:ℝ≥0∞)
    (hBefore:let full:=fun (out:Finset Out)(z:I→ℝ)=>MagneticGrid.originalJoinedDensity944 (y⁻¹•Cfull⁻¹) β z*
      (((Real.exp (lam*packet (fun i:Used=>z i.val)):ℂ))*Signed out (fun i:Used=>z i.val))
      (∀out,Integrable (full out)) ∧ (∑out:Finset Out,ENNReal.ofReal ‖∫z,full out z‖)≤Hprice):
    let post:=fun (out:Finset Out)(z:I→ℝ)=>MagneticGrid.originalJoinedDensity944 (y⁻¹•Cfull⁻¹) β z*
      (((Real.exp (lam*packet (fun i:Used=>z i.val)):ℂ))*
        actualLocalSelectedPostSignedPayload432 Used G V W Owners β ratio score e R word out (fun i:Used=>z i.val))
    (∀out,Integrable (post out)) ∧ (∑out:Finset Out,ENNReal.ofReal ‖∫z,post out z‖)≤Hprice:=by
  classical
  intro post
  let full:=fun (out:Finset Out)(z:I→ℝ)=>MagneticGrid.originalJoinedDensity944 (y⁻¹•Cfull⁻¹) β z*
      (((Real.exp (lam*packet (fun i:Used=>z i.val)):ℂ))*Signed out (fun i:Used=>z i.val))
  have he (out:Finset Out):post out=fun z=>∑src:Finset Out,actualPostWordKernel432 word out src*full src z:=by
    funext z
    unfold post full actualLocalSelectedPostSignedPayload432
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro src _
    ring
  have hInt(out:Finset Out):Integrable (post out):=by
    rw [he]
    exact integrable_finsetSum _ (fun src _=>(hBefore.1 src).const_mul _)
  have hEq(out:Finset Out):(∫z,post out z)=
      ∑src:Finset Out,actualPostWordKernel432 word out src*(∫z,full src z):=by
    rw [he,integral_finsetSum _ (fun src _=>(hBefore.1 src).const_mul _)]
    simp_rw [integral_const_mul]
    rfl
  refine ⟨hInt,?_⟩
  simp_rw [hEq]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  apply (ENNReal.ofReal_le_ofReal (actualPostWordKernelAllTargets432 word (fun src=>∫z,full src z))).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  exact hBefore.2
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedPostFullIntegratedPrice432
