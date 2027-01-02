import ActualOldLocalSelectedAssignmentPreSumIntegrated432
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
local instance b1LocalSignedOwnerDecEq:DecidableEq (originalFullSeedComponent851 G.sites G.r):=Classical.decEq _
variable (Owners:Finset (originalFullSeedComponent851 G.sites G.r))
variable (β:ℂ)(ratio:γ→(ι→ℝ)→ℂ)(score:(ι→ℝ)→ℂ)(e:κ×χ↪ι)(R:ℝ)
local notation "cnt"=> (Fintype.card {s:Seed // originalFullSeedOwner851 G.sites G.r s∈Owners}:ℝ)
local notation "Live"=>actualLocalSelectedAssignmentLive432 G V W Owners β ratio score e R
local notation "Pre"=>actualLocalSelectedAssignmentPreSum432 G V W Owners β ratio score e R
local notation "Payload"=>actualLocalSelectedAssignmentPayload432 G V W Owners β ratio score e R
local notation "Signed"=>actualLocalSelectedSignedPayload432 G V W Owners β ratio score e R
theorem actualLocalSelectedSignedDensityTotal432 (lam:ℝ)(packet:(ι→ℝ)→ℝ)(z:ι→ℝ)(density:ℂ):
    (∑out:Finset Out,‖density*((Real.exp (lam*packet z):ℂ)*Signed out z)‖)≤
      ‖density*actualLocalSelectedAssignmentTilt432 G V W Owners β ratio score e R lam packet z‖:=by
  classical
  simp only [actualLocalSelectedAssignmentSum432,Finset.mul_sum]
  calc
    _≤∑out:Finset Out,∑d:ActualSelectedSlotAssignment432 W,
      ‖density*((Real.exp (lam*packet z):ℂ)*Payload out d z)‖:=by
      apply Finset.sum_le_sum
      intro out _
      exact norm_sum_le _ _
    _=_:=by
      rw [Finset.sum_comm]
      simp only [norm_mul,actualLocalSelectedAssignmentTiltNorm432,actualLocalSelectedAssignmentPreSum432,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      simp only [Finset.mul_sum]
theorem actualLocalSelectedSignedIntegrable432 (Q:Matrix ι ι ℝ)(lam:ℝ)(packet:(ι→ℝ)→ℝ)
    (hmPacket:Measurable packet)
    (hf:∀(a:ActualSelectedSlotAssignment432 W)(out:Finset Out),Measurable (Payload out a))
    (hInt:Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z*
       actualLocalSelectedAssignmentTilt432 G V W Owners β ratio score e R lam packet z)):
    let f:=fun (out:Finset Out) z=>MagneticGrid.originalJoinedDensity944 Q β z*
      ((Real.exp (lam*packet z):ℂ)*Signed out z)
    (∀out,Integrable (f out)) ∧
      (∑out:Finset Out,‖∫ z,f out z‖)≤
      ∫ z,‖MagneticGrid.originalJoinedDensity944 Q β z*
       actualLocalSelectedAssignmentTilt432 G V W Owners β ratio score e R lam packet z‖:=by
  classical
  intro f
  have hbound:=fun z=>actualLocalSelectedSignedDensityTotal432 G V W Owners β ratio score e R lam packet z
    (MagneticGrid.originalJoinedDensity944 Q β z)
  have hmDensity:Measurable (MagneticGrid.originalJoinedDensity944 Q β):=by
    unfold MagneticGrid.originalJoinedDensity944
    have h:=originalRealQuadraticMeas944 Q
    fun_prop
  have hmSigned (out:Finset Out):Measurable (Signed out):=by
    have he:Signed out=fun z=>∑a:ActualSelectedSlotAssignment432 W,Payload out a z:=
      funext (actualLocalSelectedAssignmentSum432 G V W Owners β ratio score e R out)
    rw [he]
    exact Finset.measurable_sum _ (fun a _=>hf a out)
  have hmTilt:Measurable (fun z:ι→ℝ=>((Real.exp (lam*packet z):ℝ):ℂ)):=by fun_prop
  have hm (out:Finset Out):Measurable (f out):=
    hmDensity.mul (hmTilt.mul (hmSigned out))
  have hint(out:Finset Out):Integrable (f out):=by
    apply hInt.mono (hm out).aestronglyMeasurable
    filter_upwards [] with z
    have hz:=hbound z
    exact (Finset.single_le_sum (f:=fun a:Finset Out=>‖f a z‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ out)).trans hz
  refine ⟨hint,?_⟩
  calc
    _≤∑out:Finset Out,∫z,‖f out z‖:=Finset.sum_le_sum (fun out _=>norm_integral_le_integral_norm _)
    _=∫z,∑out:Finset Out,‖f out z‖:=by
      rw [integral_finsetSum _ (fun i _=>(hint i).norm)]
    _≤_:=integral_mono (integrable_finsetSum _ (fun i _=>(hint i).norm)) hInt.norm hbound
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedSignedDensityTotal432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualLocalSelectedSignedIntegrable432
