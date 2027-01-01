import B7ActualOldOriginalAPRawDiscardedPositive432

/-! Original A actual arbitrary fixed ordinary site gauge transform,
with physical vacuum/GaugeDensity exact invariance and product Haar
measure preservation. This is not the magnetic deck gauge action. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1SourceWellDefinedU01
open LatticeGap MeasureTheory B7ActualOldPhysicalColorGauge B7ActualOldPhysicalConjugation
open B7ActualOldVacuumGaugeGram B7ActualOldNativeDoubledNode
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def rawGaugeMove (s:Site n→SU2)(U:Config n):Config n:=fun e=>s e.1*U e*(s (advance e.1 e.2))⁻¹

theorem actual_A_fixedGauge_plaquetteGroup (s:Site n→SU2)(U:Config n)(x:Site n)(μ ν:Fin 4):
    plaquetteGroup (rawGaugeMove s U) x μ ν=s x*plaquetteGroup U x μ ν*(s x)⁻¹:=by
  unfold plaquetteGroup rawGaugeMove
  simp only [mul_inv_rev,inv_inv]
  rw [show advance (advance x μ) ν=advance (advance x ν) μ by fin_cases μ <;> fin_cases ν <;> simp [advance]]
  group

theorem actual_A_fixedGauge_density (β:ℝ)(s:Site n→SU2)(U:Config n):gaugeDensity β (rawGaugeMove s U)=gaugeDensity β U:=by
  unfold gaugeDensity
  apply Finset.prod_congr rfl;intro x _
  apply Finset.prod_congr rfl;intro μ _
  apply Finset.prod_congr rfl;intro ν _
  by_cases h:μ<ν
  · rw [if_pos h,if_pos h,←plaquette_group_matrix,←plaquette_group_matrix,actual_A_fixedGauge_plaquetteGroup,actual_plaquetteWeight_conj]
  · simp [h]

theorem actual_A_shift_general (U:Config n)(μ:Fin 4):
    shift U μ=actualPhysicalShift n μ (fun x=>U (x,μ)) (fun x=>spinSeam x μ):=by
  ext i j;rw [actualPhysicalShift_apply];rfl

theorem actual_A_fixedGauge_shift (s:Site n→SU2)(U:Config n)(μ:Fin 4):
    shift (rawGaugeMove s U) μ=physicalGaugeConj n s (shift U μ):=by
  unfold physicalGaugeConj
  rw [B7ActualOldPhysicalConjugation.gaugeConj_apply,actual_A_shift_general (rawGaugeMove s U) μ,actual_A_shift_general U μ]
  exact actualPhysicalShift_congr n μ (fun x=>U (x,μ)) s (fun x=>spinSeam x μ)

theorem actual_A_fixedGauge_majorana (s:Site n→SU2)(U:Config n)(m:ℝ):
    majoranaMatrix (rawGaugeMove s U) m=groupMatrix n 4 s*majoranaMatrix U m*(groupMatrix n 4 s)ᵀ:=by
  rw [actualA_majoranaFromShift n (rawGaugeMove s U) m,actualA_majoranaFromShift n U m]
  have ht:shift (rawGaugeMove s U)=fun μ=>physicalGaugeConj n s (shift U μ):=by
    funext μ;exact actual_A_fixedGauge_shift s U μ
  rw [ht,majoranaFromShift_congr,physicalGaugeConj_apply]

theorem actual_A_fixedGauge_vacuum (s:Site n→SU2)(U:Config n)(m:ℝ):
    vacuum (rawGaugeMove s U) m=vacuum U m:=by
  have hh:=actualPhysicalWordGauge n 0 s (majoranaMatrix U m) (fun j=>Fin.elim0 j)
  have he:fieldWord (rawGaugeMove s U) m 0 (fun j=>Fin.elim0 j)=fieldWord U m 0 (fun j=>Fin.elim0 j):=by
    unfold fieldWord
    rw [actual_A_fixedGauge_majorana]
    convert hh using 1 <;> congr 1 <;> funext j <;> exact j.elim0
  simpa only [fieldWord_empty] using he

theorem actual_A_fixedGauge_law_invariant (β m:ℝ)(s:Site n→SU2)(U:Config n):
    Alaw β m (rawGaugeMove s U)=Alaw β m U:=by
  unfold Alaw AvacAbs
  rw [actual_A_fixedGauge_density,actual_A_fixedGauge_vacuum]

local instance : Measure.IsMulRightInvariant gaugeHaar:=old_haar_right

theorem actual_rawGaugeMove_Haar (s:Site n→SU2):
    MeasurePreserving (rawGaugeMove s) (linkMeasure n) (linkMeasure n):=by
  unfold rawGaugeMove linkMeasure
  exact measurePreserving_pi (fun _ : Link n=>gaugeHaar) (fun _ : Link n=>gaugeHaar)
    (fun e=>(measurePreserving_mul_right gaugeHaar (s (advance e.1 e.2))⁻¹).comp (measurePreserving_mul_left gaugeHaar (s e.1)))
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_fixedGauge_law_invariant
#print axioms B7ActualOldOriginalObsGauge.actual_rawGaugeMove_Haar
