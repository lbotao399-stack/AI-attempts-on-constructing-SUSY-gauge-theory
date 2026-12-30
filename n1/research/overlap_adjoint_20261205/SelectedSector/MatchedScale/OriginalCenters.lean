import SelectedSector.StationaryData
import SelectedSector.LateWindow

/-! The prefix estimate gives the real centers, the positive bare
margin and the geometric half-radius needed in the longer box. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03RadiusBudget948 ActualU03SuperlogDelay948
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948
open ActualU03FitReality948 ActualU03CauchyLine948

variable {P : Plateaus} {Cg Cf E x C κ : ℝ} {i N K : ℕ}
    (S : StationaryData P Cg Cf E)
    (A : Delayed x (11 * Real.log P.L₁ / (3 * Real.pi^2)) C K)

def StationaryData.center (x : ℝ) (i N : ℕ) : Trial N :=
  fun s => centers (x:ℂ) (fun j => (S.increment i N j : ℂ)) s.val

theorem StationaryData.center_real (x : ℝ) (i N : ℕ) :
    conjugate (S.center x i N) = S.center x i N := by
  funext s
  simp [conjugate,center,centers]

theorem StationaryData.center_bound (x : ℝ) (i N : ℕ) (s : Fin (N+1)) :
    |(S.center x i N s).re - (x + 3 / Real.pi^2 * (s.val * Real.log P.L₁))| ≤
      2*Cg + 2*Cf + 8*E := by
  have h := S.prefix i N s.val (Nat.le_of_lt_succ s.isLt)
  simp only [center,centers,Complex.sub_re,Complex.ofReal_re,Complex.re_sum]
  rw [abs_sub_comm]
  convert h using 2
  ring

include A in
theorem StationaryData.margin (hm : 2*κ+(2*Cg+2*Cf+8*E) < x/2) (i N : ℕ) :
    2*κ + ActualU03RadiusBudget948.radius (x+N*(11*Real.log P.L₁/(3*Real.pi^2))) <
      (S.center x i N (Fin.last N)).re := by
  have he := (abs_le.mp (S.center_bound x i N (Fin.last N))).1
  rw [Fin.val_last] at he
  have hn : 0 ≤ 3/Real.pi^2 * (N * Real.log P.L₁) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) P.log_pos.le)
  have e : N * (11 * Real.log P.L₁ / (3*Real.pi^2)) =
      11/9 * (3/Real.pi^2 * (N*Real.log P.L₁)) := by ring
  have h := A.quarter N
  rw [e] at h ⊢
  linarith only [A.pos,hm,hn,he,h]

theorem StationaryData.half (hr : (3:ℝ)/Real.pi^2 * ((K:ℝ)*Real.log P.L₁) +
    (2*Cg+2*Cf+8*E) + 1 < ActualU03RadiusBudget948.radius x/100) (i N : ℕ) :
    ‖∑ j ∈ Finset.range K, (S.increment i (N+K) j : ℂ)‖ ≤ ActualU03RadiusBudget948.radius x/2 := by
  have hn : 0 ≤ 3/Real.pi^2 * (K * Real.log P.L₁) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) P.log_pos.le)
  have h := S.prefix i (N+K) K (Nat.le_add_left K N)
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_le]
  rw [abs_le] at h
  constructor <;> linarith only [S.price,h,hn,hr]

#print axioms XuGap.SelectedSector.StationaryData.center
#print axioms XuGap.SelectedSector.StationaryData.center_real
#print axioms XuGap.SelectedSector.StationaryData.center_bound
#print axioms XuGap.SelectedSector.StationaryData.margin
#print axioms XuGap.SelectedSector.StationaryData.half
end XuGap.SelectedSector
