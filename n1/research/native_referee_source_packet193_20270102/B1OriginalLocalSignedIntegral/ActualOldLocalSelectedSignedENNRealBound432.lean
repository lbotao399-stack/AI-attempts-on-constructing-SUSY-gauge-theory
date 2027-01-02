import ActualOldLocalSelectedSignedIntegrable432
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
 ActualWickPhysicalKey851 ActualWickGeneratedBase851 ActualRecordPathAssignments851
 ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
 ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
open MeasureTheory Matrix
open scoped BigOperators ENNReal
noncomputable section
set_option quotPrecheck false
variable {Y Seed F B C K A H Fr De Tag Pr Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]
variable {γ ι κ χ:Type}[Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))
local instance b1LocalSignedPriceOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)(e:κ×χ↪ι)(R:ℝ)
local notation "cnt"=> (Fintype.card {s:Seed // originalFullSeedOwner851 G.sites G.r s∈Owners}:ℝ)
local notation "Live"=>actualLocalSelectedAssignmentLive432 G V W Owners β ratio score e R
local notation "Pre"=>actualLocalSelectedAssignmentPreSum432 G V W Owners β ratio score e R
local notation "Payload"=>actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R
local notation "Signed"=>actualLocalSelectedSignedPayload432 G V W Owners β ratio score e R
theorem actualLocalSelectedSignedENNRealBound432 (Q:Matrix ι ι ℝ)(lam:ℝ)(packet:(ι→ℝ)→ℝ)
    (hmPacket:Measurable packet)
    (hf:∀(a:ActualSelectedSlotAssignment432 W)(out:Finset Out),Measurable (Payload out a))
    (H:ℝ≥0∞)
    (hPre:(∫⁻z,∑a:ActualSelectedSlotAssignment432 W,∑out:Finset Out,
       ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z*
         ((Real.exp (lam*packet z):ℂ)*Payload out a z)‖)≤H)
    (hInt:Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z*
       actualLocalSelectedAssignmentTilt432 G V W Owners β ratio score e R lam packet z)):
    let f:=fun (out:Finset Out) z=>MagneticGrid.originalJoinedDensity944 Q β z*
      ((Real.exp (lam*packet z):ℂ)*Signed out z)
    (∀out,Integrable (f out)) ∧ (∑out:Finset Out,ENNReal.ofReal ‖∫z,f out z‖)≤H:=by
  classical
  intro f
  have h:=actualLocalSelectedSignedIntegrable432 G V W Owners β ratio score e R Q lam packet hmPacket hf hInt
  refine ⟨h.1,?_⟩
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  apply (ENNReal.ofReal_le_ofReal h.2).trans
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt.norm (Filter.Eventually.of_forall fun _=>norm_nonneg _)]
  simp_rw [actualLocalSelectedAssignmentDensitySum432 G V W Owners β ratio score e R lam packet] at hPre
  exact hPre
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedSignedENNRealBound432
