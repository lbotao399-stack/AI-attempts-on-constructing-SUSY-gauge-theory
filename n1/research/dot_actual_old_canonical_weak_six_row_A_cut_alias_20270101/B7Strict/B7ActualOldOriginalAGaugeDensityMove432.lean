import B7ActualOldVacuumTwoCutGauge432
import B7ActualOldVacuumGaugeWeightConj432
import XuGap.ActualU1GaugeAdmissionU01

/-! Actual original A raw gauge action and same old fundamental Wilson
collar density, no magnetic transition or spin change in gauge scalar. -/
noncomputable section
namespace B7ActualOldOriginalA
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open B7ActualOldVacuumGaugeGram B7ActualOldVacuumTwoCut
open scoped Matrix BigOperators
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]

theorem actual_A_plaquetteGroup_move (U:Config (2*P))(x:Site (2*P))(μ ν:Fin 4):
    plaquetteGroup (moved P hP U) x μ ν=
      cutGauge P hP U x*plaquetteGroup U x μ ν*(cutGauge P hP U x)⁻¹:=by
  unfold plaquetteGroup moved
  simp only [mul_inv_rev,inv_inv]
  rw [show advance (advance x μ) ν=advance (advance x ν) μ by
    fin_cases μ <;> fin_cases ν <;> simp [advance]]
  group

theorem actual_A_plaquetteWeight_move (β:ℝ)(U:Config (2*P))(x:Site (2*P))(μ ν:Fin 4):
    plaquetteWeight β (plaquette (moved P hP U) x μ ν)=plaquetteWeight β (plaquette U x μ ν):=by
  rw [←plaquette_group_matrix (moved P hP U) x μ ν,←plaquette_group_matrix U x μ ν,
    actual_A_plaquetteGroup_move P hP U x μ ν,
    actual_plaquetteWeight_conj]

theorem actual_A_gaugeDensity_move (β:ℝ)(U:Config (2*P)):
    gaugeDensity β (moved P hP U)=gaugeDensity β U:=by
  unfold gaugeDensity
  apply Finset.prod_congr rfl
  intro x hx
  apply Finset.prod_congr rfl
  intro μ hμ
  apply Finset.prod_congr rfl
  intro ν hν
  by_cases h:μ<ν
  · simp only [if_pos h]
    exact actual_A_plaquetteWeight_move P hP β U x μ ν
  · simp [h]

end B7ActualOldOriginalA
#print axioms B7ActualOldOriginalA.actual_A_gaugeDensity_move
