import Recovered.Road
import Recovered.Partner

/-! The lifted entries of arbitrary end paths respect the physical spin convention. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Config Op SU2)
open XuGap.ActualNativeQColor XuGap.ActualNativeColorMatrix
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n k : ℕ} [NeZero n] {a : ℝ} {A : Config n}
theorem road_partner (p : Road n) (A : Config n) : partner (p.op A) (p.op A) := by
  intro i j
  have h (g : SU2) (i j : Fin 3) : star (adMatrix g i j) = adMatrix g i j := by
    simp [adMatrix]
  rw [Road.op,lifted_entry,lifted_entry]
  rcases i with ⟨x,s⟩
  rcases j with ⟨y,t⟩
  fin_cases s <;> fin_cases t <;> simp [flipIndex,signAt,h]

theorem dressed_partner {X Y : COp} (b : partner X Y) (p r : Road n) (A : Config n) :
    partner (p.op A * X * r.op A) (p.op A * Y * r.op A) :=
  partner_mul (partner_mul (road_partner _ _) b) (road_partner _ _)

#print axioms XuGap.MagneticGrid.Recovered.road_partner
#print axioms XuGap.MagneticGrid.Recovered.dressed_partner

end XuGap.MagneticGrid.Recovered
end
