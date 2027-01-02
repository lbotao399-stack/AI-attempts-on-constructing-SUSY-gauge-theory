import Su2Block.Mean

/-! Each finer regulator is obtained by subdividing every edge into three. All levels retain the same physical side and the original four cuts. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable (r : FixedRegulator)

def refined : ℕ → FixedRegulator
  | 0 => r
  | j+1 => fineRegulator (refined j)

abbrev period (j : ℕ) := (refined r j).geometry.n

theorem refinement (j : ℕ) :
    period r j = r.geometry.n * 3^j ∧ (refined r j).spacing * (3:ℝ)^j = r.spacing ∧
      (refined r j).beta = r.beta := by
  induction j with
  | zero => simp [period,refined]
  | succ j ih =>
    change period r j * 3 = _ ∧ (refined r j).spacing / 3 * 3^(j+1) = _ ∧
      (refined r j).beta = _
    refine ⟨by rw [ih.1,pow_succ,Nat.mul_assoc],?_,ih.2.2⟩
    rw [pow_succ,← ih.2.1]
    ring

def coarsen : (j : ℕ) → Config (period r j) → r.gaugeConfig
  | 0, U => U
  | j+1, U => coarsen j (path (n:=period r j) U)

theorem coarsen_continuous (j : ℕ) : Continuous (coarsen r j) := by
  induction j with
  | zero => exact continuous_id
  | succ j ih => exact ih.comp (path_continuous (period r j))

def hierarchical : (j : ℕ) → Config (period r j) → Matrix r.slots (Slot (period r j)) ℂ
  | 0, _ => (1 : Op r.geometry.n)
  | j+1, U => hierarchical j (path (n:=period r j) U) * average (n:=period r j) U

def dilation : (j : ℕ) → Config (period r j) → Matrix r.slots (Slot (period r j)) ℂ
  | 0, _ => (1 : Op r.geometry.n)
  | j+1, U => dilation j (path (n:=period r j) U) * mean (n:=period r j) U

def covariance (j : ℕ) : ℝ := (1 - ((3:ℝ)^j)⁻¹)/2

theorem covariance_pos (j : ℕ) : 0 < covariance (j+1) := by
  unfold covariance
  exact half_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))))

theorem covariance_step (j : ℕ) :
    covariance (j+1) = 1/3 + covariance j/3 ∧
    covariance (j+1) = covariance j + 1/3 * ((3:ℝ)^j)⁻¹ := by
  unfold covariance
  rw [pow_succ,mul_inv]
  constructor <;> ring

end XuGap.Su2Construction.Block
end
