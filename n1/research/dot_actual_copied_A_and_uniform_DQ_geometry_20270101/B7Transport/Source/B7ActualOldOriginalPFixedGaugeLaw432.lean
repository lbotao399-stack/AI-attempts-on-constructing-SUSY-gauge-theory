import B7ActualOldOriginalAPRawHalfMass432

/-! Original arbitrary site gauge motion of magnetic P, using actual
seam transition on endpoint, ordinary action only on nonwrapping links.
This is the true P law symmetry, not the ordinary raw A action. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open LatticeGap LatticeDag.Periodic B7ActualOldOriginalP B7ActualOldPhysicalColorGauge B7ActualOldPhysicalConjugation
open B7ActualOldVacuumGaugeGram B7ActualOldNativeDoubledNode MeasureTheory Recon.Flux
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def rawMagneticGaugeMove (s:Site n→SU2)(U:Config n):Config n:=fun e=>
    s e.1*U e*step e.1 e.2*(s (advance e.1 e.2))⁻¹*(step e.1 e.2)⁻¹

theorem actual_P_gaugeMove_eq_A_nonwrap (s:Site n→SU2)(U:Config n)(e:Link n)
    (h:(coord e.1 e.2).val+1≠n):rawMagneticGaugeMove s U e=rawGaugeMove s U e:=by
  simp [rawMagneticGaugeMove,rawGaugeMove,step,h]

theorem actual_P_fixedGauge_seamLink (s:Site n→SU2)(U:Config n)(x:Site n)(μ:Fin 4):
    Magnetic.seamLink (rawMagneticGaugeMove s U) x μ=s x*Magnetic.seamLink U x μ*(s (advance x μ))⁻¹:=by
  simp only [seamLink_eq,rawMagneticGaugeMove]
  group

theorem actual_P_fixedGauge_physicalPlaquette (s:Site n→SU2)(U:Config n)(x:Site n)(μ ν:Fin 4):
    physicalPlaquette (rawMagneticGaugeMove s U) x μ ν=s x*physicalPlaquette U x μ ν*(s x)⁻¹:=by
  simp only [physicalPlaquette,actual_P_fixedGauge_seamLink,mul_inv_rev,inv_inv]
  rw [show advance (advance x μ) ν=advance (advance x ν) μ by fin_cases μ <;> fin_cases ν <;> simp [advance]]
  group

theorem actual_P_fixedGauge_embedded (s:Site n→SU2)(U:Config n)(x:Site n)(μ ν:Fin 4)(h:μ≠ν):
    plaquette (Magnetic.lift (rawMagneticGaugeMove s U)) (Magnetic.embed x) μ ν=
    fundamental (s x)*plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν*fundamental ((s x)⁻¹):=by
  rw [actual_embedded_plaquette_eq _ _ _ _ h,actual_embedded_plaquette_eq U _ _ _ h,actual_P_fixedGauge_physicalPlaquette]
  simp [fund_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]

theorem actual_P_fixedGauge_density (β:ℝ)(s:Site n→SU2)(U:Config n):
    Magnetic.gaugeDensity β (rawMagneticGaugeMove s U)=Magnetic.gaugeDensity β U:=by
  unfold Magnetic.gaugeDensity
  apply Finset.prod_congr rfl;intro x _
  apply Finset.prod_congr rfl;intro μ _
  apply Finset.prod_congr rfl;intro ν _
  by_cases h:μ<ν
  · rw [if_pos h,if_pos h,actual_P_fixedGauge_embedded s U x μ ν h.ne,←plaquette_group_matrix,←fund_mul,←fund_mul,actual_plaquetteWeight_conj]
  · simp [h]

theorem actual_P_shift_general (U:Config n)(μ:Fin 4):
    Magnetic.shift U μ=actualPhysicalShift n μ (fun x=>Magnetic.seamLink U x μ) (fun _=>1):=by
  ext i j;simp [Magnetic.shift,actualPhysicalShift_apply]

theorem actual_P_fixedGauge_shift (s:Site n→SU2)(U:Config n)(μ:Fin 4):
    Magnetic.shift (rawMagneticGaugeMove s U) μ=physicalGaugeConj n s (Magnetic.shift U μ):=by
  unfold physicalGaugeConj
  rw [gaugeConj_apply,actual_P_shift_general (rawMagneticGaugeMove s U) μ,actual_P_shift_general U μ]
  have h:(fun x=>Magnetic.seamLink (rawMagneticGaugeMove s U) x μ)=fun x=>s x*Magnetic.seamLink U x μ*(s (advance x μ))⁻¹:=by
    funext x;exact actual_P_fixedGauge_seamLink s U x μ
  rw [h,actualPhysicalShift_congr]

theorem actual_P_fixedGauge_majorana (s:Site n→SU2)(U:Config n)(m:ℝ):
    Magnetic.majorana (rawMagneticGaugeMove s U) m=groupMatrix n 4 s*Magnetic.majorana U m*(groupMatrix n 4 s)ᵀ:=by
  change majoranaFromShift n (Magnetic.shift (rawMagneticGaugeMove s U)) m=groupMatrix n 4 s*majoranaFromShift n (Magnetic.shift U) m*(groupMatrix n 4 s)ᵀ
  have ht:Magnetic.shift (rawMagneticGaugeMove s U)=fun μ=>physicalGaugeConj n s (Magnetic.shift U μ):=by
    funext μ;exact actual_P_fixedGauge_shift s U μ
  rw [ht,majoranaFromShift_congr,physicalGaugeConj_apply]

theorem actual_P_fixedGauge_vacuum (s:Site n→SU2)(U:Config n)(m:ℝ):
    Magnetic.berezin (rawMagneticGaugeMove s U) m 1=Magnetic.berezin U m 1:=by
  rw [actual_P_empty_eq_vac,actual_P_empty_eq_vac]
  unfold vac pfaffianOrdered
  rw [actual_P_fixedGauge_majorana]
  have hh:=actualPhysicalWordGauge n 0 s (Magnetic.majorana U m) (fun j=>Fin.elim0 j)
  convert hh using 1 <;> congr 1 <;> funext j <;> exact j.elim0

theorem actual_P_fixedGauge_law_invariant (β m:ℝ)(s:Site n→SU2)(U:Config n):
    Plaw β m (rawMagneticGaugeMove s U)=Plaw β m U:=by
  unfold Plaw PvacAbs
  rw [actual_P_fixedGauge_density,actual_P_fixedGauge_vacuum]

local instance : Measure.IsMulRightInvariant gaugeHaar:=old_haar_right

theorem actual_rawMagneticGaugeMove_Haar (s:Site n→SU2):
    MeasurePreserving (rawMagneticGaugeMove s) (linkMeasure n) (linkMeasure n):=by
  have h:(rawMagneticGaugeMove s)=fun U e=>s e.1*U e*(step e.1 e.2*(s (advance e.1 e.2))⁻¹*(step e.1 e.2)⁻¹):=by
    funext U e;unfold rawMagneticGaugeMove;group
  rw [h];unfold linkMeasure
  exact measurePreserving_pi (fun _ : Link n=>gaugeHaar) (fun _ : Link n=>gaugeHaar)
    (fun e=>(measurePreserving_mul_right gaugeHaar (step e.1 e.2*(s (advance e.1 e.2))⁻¹*(step e.1 e.2)⁻¹)).comp (measurePreserving_mul_left gaugeHaar (s e.1)))
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_P_fixedGauge_law_invariant
#print axioms B7ActualOldOriginalObsGauge.actual_rawMagneticGaugeMove_Haar
