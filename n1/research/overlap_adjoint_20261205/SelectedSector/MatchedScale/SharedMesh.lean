import SelectedSector.EveryDepth

/-! Occupied trajectory §1. A stationary reading is indexed by the
side in sites and the accumulated width from the microscopic lattice.
Both readings are made before the fitted coupling is selected. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

def Plateaus.sites (P : Plateaus) (i j : ℕ) : ℕ := P.n₀ * 3^i * P.L₁^j

theorem Plateaus.sites_real (P : Plateaus) (i j p N : ℕ) :
    ((P.sites i j : ℕ) : ℝ) = (P.fullMesh p N).sideAt i j := by
  simp [Plateaus.sites,Mesh.sideAt,Mesh.terminal,fullMesh,cut]

theorem Plateaus.sites_shift (P : Plateaus) {l : ℕ} (hl : P.L₁ = 3^l)
    (i K s : ℕ) : P.sites (i+l*K) s = P.sites i (K+s) := by
  rw [Plateaus.sites,Plateaus.sites,pow_add,pow_add,hl,pow_mul]
  ring

theorem Plateaus.width_shift (P : Plateaus) (N K s : ℕ) :
    P.L₁^(N-s) = P.L₁^(N+K-(K+s)) := by rw [show N+K-(K+s) = N-s by omega]

def Plateaus.atStep (P : Plateaus) {F : Type*} (u : ℕ → ℕ → F)
    (i N s : ℕ) : F := u (P.sites i s) (P.L₁^(N-s))

theorem Plateaus.atStep_shift (P : Plateaus) {l : ℕ} (hl : P.L₁ = 3^l)
    {F : Type*} (u : ℕ → ℕ → F) (i N K s : ℕ) :
    P.atStep u (i+l*K) N s = P.atStep u i (N+K) (K+s) := by
  rw [atStep,atStep,P.sites_shift hl,P.width_shift]

theorem Plateaus.log_pos (P : Plateaus) : 0 < Real.log P.L₁ :=
  Real.log_pos (by exact_mod_cast P.large : (1:ℝ) < P.L₁)

#print axioms XuGap.SelectedSector.Plateaus.sites
#print axioms XuGap.SelectedSector.Plateaus.sites_real
#print axioms XuGap.SelectedSector.Plateaus.sites_shift
#print axioms XuGap.SelectedSector.Plateaus.width_shift
#print axioms XuGap.SelectedSector.Plateaus.atStep
#print axioms XuGap.SelectedSector.Plateaus.atStep_shift
#print axioms XuGap.SelectedSector.Plateaus.log_pos
end XuGap.SelectedSector
