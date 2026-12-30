import Recovered.Tower

/-! The complete mass at each stage is the actual rooted row and column mass. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryVariableRoster948
open XuGap.ActualStationaryCompleteRosterHistory948
open XuGap.ActualStationaryPlateauRecovery948
variable {B R : ℝ} {i d N : ℕ}
variable {k : ℕ}
variable {b : Caps}

theorem first_mass (H : Tower N b) :
    ∀ j, H.i+H.u ≤ j → j ≤ N → H.f.mass j ≤ b.first :=
  recover_finite H.f.mass b.h1.le le_rfl H.pay1
    (fun j t u => (H.step1 j t u).mass_step)

theorem second_mass (H : Tower N b) :
    ∀ j, H.i+H.u+H.v ≤ j → j ≤ N → H.g.mass j ≤ b.second :=
  recover_finite H.g.mass b.h2.le le_rfl H.pay2
    (fun j t u => (H.step2 j t u (first_mass H j t u.le)
      (first_mass H (j+1) (by omega) u)).mass_step)

theorem scalar_mass (H : Tower N b) :
    ∀ j, H.i+H.u+H.v+H.w ≤ j → j ≤ N → H.s.mass j ≤ b.scalar :=
  recover_finite H.s.mass b.hs.le le_rfl H.pay3
    (fun j t u => (H.step3 j t u (first_mass H j (by omega) u.le)
      (first_mass H (j+1) (by omega) u) (second_mass H j t u.le)
      (second_mass H (j+1) (by omega) u)).mass_step)

theorem recovered (H : Tower N b) :
    H.f.mass N ≤ b.first ∧ H.g.mass N ≤ b.second ∧ H.s.mass N ≤ b.scalar := by
  have t := H.length
  exact ⟨first_mass H _ (by omega) le_rfl,second_mass H _ (by omega) le_rfl,
    scalar_mass H _ t le_rfl⟩

#print axioms XuGap.MagneticGrid.Recovered.first_mass
#print axioms XuGap.MagneticGrid.Recovered.second_mass
#print axioms XuGap.MagneticGrid.Recovered.scalar_mass
#print axioms XuGap.MagneticGrid.Recovered.recovered

end XuGap.MagneticGrid.Recovered
end
