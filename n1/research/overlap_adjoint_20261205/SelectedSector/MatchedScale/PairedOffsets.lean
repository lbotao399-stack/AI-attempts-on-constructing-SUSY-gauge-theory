import SelectedSector.StateEquality
import SelectedSector.ForwardWindow

/-! Occupied trajectory (2), reset (7) and Division periods (2).
Only scalar readings for solutions in the first K levels are used.
The remainder needs a bound at the identity only. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948
open ActualU03FixedTrajectory948 ActualU03FitReality948 ActualU03UniformFit948

open ActualU03GaugeReading948
variable {X U : Type*} {H : RawHistory X U}
    {B : EveryDepth} {K : ℕ} {W : ℕ → ℕ → ℂ → ℂ} {R : ℝ}


def PairedStep.residual (T : PairedStep X U) (Y : X) (β u : ℝ) (e : U) : ℝ :=
  T.scalar Y e - logLine u β T.action T.loop T.occupied 0 e

theorem PairedStep.residual_eq (T : PairedStep X U) (Y : X) {β u : ℝ}
    (e : U) {r : U → ℝ} (h : T.scalar Y = logLine u β T.action T.loop T.occupied r) :
    T.residual Y β u e = r e := by
  simp [residual,h,logLine]

theorem PairedStep.offset (T : PairedStep X U) (Y : X) (β : ℝ) (e : U)
    {u v a b : ℝ} (hu : |T.residual Y β u e| ≤ a) (hv : |T.residual Y β v e| ≤ b) :
    |u-v| ≤ a+b := by
  have he : u-v = T.residual Y β v e - T.residual Y β u e := by
    unfold residual logLine
    ring
  rw [he,abs_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hu hv)

structure PairedOffsets (B : EveryDepth) (H : RawHistory X U) (K : ℕ) (R : ℝ)
    (W : ℕ → ℕ → ℂ → ℂ) where
  identity : ℕ → ℕ → U
  error : ℕ → ℝ
  cost : ℕ → ℝ
  read : ∀ i N, ∀ t : ℝ, |t| ≤ R/4 →
    ∃ Y u, H.walk B.P B.κ i (solved (B.fit i N).packet t) Y ∧
      (W i N t).re = (u : ℕ → ℝ) 0 ∧
      (∀ s : Fin (N+1), s.val ≤ K →
        |(B.P.atStep H.step i N s.val).residual (Y s) (solved (B.fit i N).packet t s).re
          (u s.val) (B.P.atStep identity i N s.val)| ≤ error s.val * (B.P.sites i s.val : ℝ)^4) ∧
      (∀ j < K, j < N → |u (j+1) - u j| ≤ cost j * (B.P.sites i j : ℝ)^4)

theorem offset_steps {u d : ℕ → ℝ} (h : ∀ j < K, |u (j+1) - u j| ≤ d j) :
    |u K - u 0| ≤ ∑ j ∈ Finset.range K, d j := by
  rw [← Finset.sum_range_sub u K]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
    h j (Finset.mem_range.mp hj))

#print axioms XuGap.SelectedSector.PairedStep.residual
#print axioms XuGap.SelectedSector.PairedStep.residual_eq
#print axioms XuGap.SelectedSector.PairedStep.offset
#print axioms XuGap.SelectedSector.PairedOffsets
#print axioms XuGap.SelectedSector.offset_steps
end XuGap.SelectedSector
