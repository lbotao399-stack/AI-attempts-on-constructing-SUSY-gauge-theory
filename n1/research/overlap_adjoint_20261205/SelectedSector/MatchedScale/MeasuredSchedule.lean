import SelectedSector.RawFit
import SelectedSector.PrefixWindow

/-! Construct the family at every depth with no supplied Tuning,
trajectory, bare slope, or independent list of stationary increments. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03RadiusBudget948 ActualU03SuperlogDelay948
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948
open ActualU03FitReality948 ActualU03CauchyLine948
open Metric
variable {P : Plateaus} {Cg Cf E x C κ : ℝ} {i N K : ℕ}
    (S : StationaryData P Cg Cf E)
    (A : Delayed x (11 * Real.log P.L₁ / (3 * Real.pi^2)) C K)

variable (hm : 2*κ+(2*Cg+2*Cf+8*E) < x/2)
    (D : ∀ i N, S.corrections x C i N)

def StationaryData.reading (p i N : ℕ) :
    StationaryRead (P.fullMesh p N) i (S.tuning A (D i N) hm) Cg Cf E where
  ug := P.atStep S.ug i N
  uf := P.atStep S.uf i N
  H := S.H i N
  J := S.J i N
  actual _ _ := rfl
  gauge := S.gauge i N
  restricted := S.restricted i N
  thermal j hj := by
    have h := S.thermal i N j hj
    rw [P.sites_real i j p N] at h
    exact h
  comparison j hj := by
    have h := S.comparison i N j hj
    rw [P.sites_real i j p N] at h
    exact h
  error_nonneg := S.error_nonneg
  radius := le_rfl

variable {p j l : ℕ} (hp : P.k p = 1) (hn : P.n₀ = 32*3^j)
    (hl : P.L₁ = 3^l) (hlp : 0 < l)

def StationaryData.family : EveryDepth where
  P := P
  p := p
  step := hp
  j := j
  l := l
  pos := hlp
  reference := hn
  scale := hl
  x := x
  κ := κ
  lo := 0
  hi := ActualU03RadiusBudget948.radius x / 64
  lt := div_pos A.radius_pos (by norm_num)
  fit i N := S.tuning A (D i N) hm
  room _ _ _ h := A.room h
  Cg := Cg
  Cf := Cf
  E := E
  read := S.reading A hm D p

theorem StationaryData.disk_room (i N : ℕ) :
    ActualU03RadiusBudget948.radius x / 8 ≤ (S.packet A (D i N)).r 0 / 8 := by
  change _ ≤ ActualU03RadiusBudget948.radius (x+(0:ℕ)*(11*Real.log P.L₁/(3*Real.pi^2)))/8
  simp

theorem StationaryData.delay (i N j : ℕ) :
    (S.packet A (D i (N+K))).d j ≤ (K:ℝ)⁻¹ :=
  A.small _ (A.at_level j)

#print axioms XuGap.SelectedSector.StationaryData.reading
#print axioms XuGap.SelectedSector.StationaryData.family
#print axioms XuGap.SelectedSector.StationaryData.disk_room
#print axioms XuGap.SelectedSector.StationaryData.delay
end XuGap.SelectedSector
