import Regularity.SharedClock

/-!
# Resolving every fixed inverse power of the original block radius
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory

open XuGap.NativePTransitions947 (Vec)
open XuGap.ActualStationaryHistoryProvider948
open XuGap.ActualStationaryHistoryNativeBand948
open XuGap.MagneticFock947
variable {S : MagneticScales} {p : PatchChoice} {a b : Vec}
variable {δ c C P : ℝ} {N : ℕ} {Λ Hist : Type*} {r : OriginalHistory Hist}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (t : Micro S) : NeZero t.side := ⟨(micro_side t).ne'⟩


def inverseScale (x : ℝ) (k : ℕ) := (1+(blockRadius x:ℝ))^k

def shrinking (x : ℝ) (k : ℕ) := (inverseScale x k)⁻¹

theorem inverseScale_pos (x : ℝ) (k : ℕ) : 0 < inverseScale x k := by
  unfold inverseScale
  positivity

theorem shrinking_pos (x : ℝ) (k : ℕ) : 0 < shrinking x k :=
  inv_pos.mpr (inverseScale_pos x k)

theorem block_escape : Tendsto (fun x : ℝ => (blockRadius x:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' _ _ Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x q
  exact le_trans (by nlinarith : Real.log x ≤ (Real.log x)^2) (Nat.le_ceil _)

theorem shrinking_limit {k : ℕ} (d : 0 < k) :
    Tendsto (fun x : ℝ => shrinking x k) atTop (𝓝 0) := by
  unfold shrinking inverseScale
  apply Tendsto.inv_tendsto_atTop
  exact (tendsto_pow_atTop d.ne').comp
    (tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one) block_escape)

theorem sufficient_side (P : ℝ) (k N : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ (S : MagneticScales), S.x = x → ∀ _ : Boxes S,
      P < (S.n:ℝ)*shrinking x k^(N+2) := by
  filter_upwards [side_late P (k*(N+2))] with x e
  intro S h Y
  have u : targetSide x ≤ (S.n:ℝ) := by
    rw [←h,Y.side]
    exact (least_period _ _).1
  rw [shrinking,inv_pow,←div_eq_mul_inv,lt_div_iff₀ (pow_pos (inverseScale_pos _ _) _)]
  unfold inverseScale
  rw [←pow_mul]
  exact e.trans_le u

#print axioms XuGap.MagneticGrid.Regularity.inverseScale
#print axioms XuGap.MagneticGrid.Regularity.shrinking
#print axioms XuGap.MagneticGrid.Regularity.inverseScale_pos
#print axioms XuGap.MagneticGrid.Regularity.shrinking_pos
#print axioms XuGap.MagneticGrid.Regularity.block_escape
#print axioms XuGap.MagneticGrid.Regularity.shrinking_limit
#print axioms XuGap.MagneticGrid.Regularity.sufficient_side

end XuGap.MagneticGrid.Regularity
