import XuGap.ActualPointWindowEq13
import XuGap.ActualNativeChargeRaw
import XuGap.ActualGeneratorWeak

noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)

theorem actualWindowCap_scaledGenerator (e:ℝ) (he:0<e) (j:ℕ) (v:H) :
    S.read (actualWindowEnergyCap e j) (actualEnergyWindow S e j v) =
      (↑(e⁻¹):ℂ) • (X.fields.susy.P 0 (actualRawWindowCore S e j v):H) := by
  let E:=e*(j+2)
  let u:=actualRawWindowCore S e j v
  have hu:(u:H)=actualEnergyWindow S e j v:=actualEnergyWindow_core_coe e he.le j v
  have hfix:S.cut E u=(u:H):=by
    rw [hu,←ContinuousLinearMap.mul_apply,actualEnergyWindow_inside S e E he.le j le_rfl]
  have hE:0≤E:=by unfold E; positivity
  have hPfix:S.cut E (X.fields.susy.P 0 u)= (X.fields.susy.P 0 u:H) :=
    (X.generator_map 0 (S.cut E) u u hfix.symm
      (fun t=>(S.U_cut _ _).symm)).symm
  have h:= (X.generators 0).energy E hE u
  rw [hPfix,hu] at h
  rw [h]
  unfold JointSpectrum.HP
  have hh:S.read (actualWindowEnergyCap e j)*actualEnergyWindow S e j =
      (↑(e⁻¹):ℂ) • (S.read (fun p=> (firstMoment E p:ℂ))*actualEnergyWindow S e j) := by
    unfold actualEnergyWindow
    rw [←S.mul (actualWindowEnergyCap_bounded e j) (actualEnergyWindowSymbol_bounded e j),
        ←S.mul (firstMoment_bounded E) (actualEnergyWindowSymbol_bounded e j),
        ←S.scale _ ((firstMoment_bounded E).product (actualEnergyWindowSymbol_bounded e j))]
    apply S.congr ((actualWindowEnergyCap_bounded e j).product (actualEnergyWindowSymbol_bounded e j))
      (BoundedSymbol.scale _ ((firstMoment_bounded E).product (actualEnergyWindowSymbol_bounded e j)))
    intro p hp
    by_cases hw:actualEnergyWindowSymbol e j p=0
    · simp [hw]
    · have hmem:p.1≤E:=by
        by_contra hn
        apply hw
        simp [actualEnergyWindowSymbol,E,hn]
      rw [actualWindowEnergyCap_eq e he j p hp hw]
      simp [firstMoment,hmem,max_eq_left ((norm_nonneg _).trans hp),Complex.ofReal_mul,mul_assoc]
  rw [←ContinuousLinearMap.mul_apply,hh,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.mul_apply]

theorem actualWindow_scaledP_commute (e:ℝ) (he:0<e) (j:ℕ) (v:S.resolution.smooth) :
    actualEnergyWindow S e j (((↑(e⁻¹):ℂ) • X.fields.susy.P 0 v):S.resolution.smooth) =
      S.read (actualWindowEnergyCap e j) (actualEnergyWindow S e j v) := by
  rw [actualWindowCap_scaledGenerator X e he j v,Submodule.coe_smul,map_smul]
  congr 1
  exact (X.generator_map 0 (actualEnergyWindow S e j) v (actualRawWindowCore S e j v)
      (actualEnergyWindow_core_coe (S:=S) e he.le j v)
      (fun t=>(actualWindow_move_commute (S:=S) e j (t • axis 0)).symm)).symm

theorem actualRawWindowCore_scaledP (e:ℝ) (he:0<e) (j:ℕ) (v:H) :
    actualRawWindowCore S e j (S.read (actualWindowEnergyCap e j) v) =
      (↑(e⁻¹):ℂ) • X.fields.susy.P 0 (actualRawWindowCore S e j v) := by
  apply Subtype.ext
  rw [actualEnergyWindow_core_coe e he.le j,Submodule.coe_smul,←actualWindowCap_scaledGenerator X e he j v]
  rw [←ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply]
  unfold actualEnergyWindow
  rw [←S.mul (actualEnergyWindowSymbol_bounded e j) (actualWindowEnergyCap_bounded e j),
      ←S.mul (actualWindowEnergyCap_bounded e j) (actualEnergyWindowSymbol_bounded e j)]
  exact DFunLike.congr_fun (congrArg S.read (funext fun p=>mul_comm (actualEnergyWindowSymbol e j p) (actualWindowEnergyCap e j p))) v

#print axioms XuGap.ActualUltraPreHilbert.actualWindowCap_scaledGenerator
#print axioms XuGap.ActualUltraPreHilbert.actualWindow_scaledP_commute
#print axioms XuGap.ActualUltraPreHilbert.actualRawWindowCore_scaledP
end ActualUltraPreHilbert
end XuGap
