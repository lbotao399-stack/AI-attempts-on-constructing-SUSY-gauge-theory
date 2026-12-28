import XuGap.IntervalTable

/-!
# Convergent rows on rapidly decreasing energy vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {m : ℕ} {C : ℝ} {R : UnitResolution H}

variable {D : Type*} [AddCommGroup D] [Module ℂ D] [CompleteSpace H]
  (A : IntervalTable R m C) (E : EnergyPieces D H)

theorem square_weight_sum : Summable (fun k : ℕ => 1 / (1+(k:ℝ))^2) := by
  simpa [Nat.cast_add,add_comm] using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))

def IntervalTable.row (f : TimeTest) (u : D) (j : ℕ) : H :=
  ∑' k, A.entry f j k (E.piece k u)

theorem IntervalTable.summable (f : TimeTest) (u : D) (j : ℕ) :
    Summable (fun k => A.entry f j k (E.piece k u)) := by
  apply Summable.of_norm_bounded _ (square_weight_sum.mul_left (tableCost 0 m C f * E.p (0+m+2) u))
  intro k
  simpa only [pow_zero,one_mul] using A.cell_bound E f u 0 j k

theorem IntervalTable.row_norm (f : TimeTest) (u : D) (r j : ℕ) :
    (1+(j:ℝ))^r * ‖A.row E f u j‖ ≤ 2 * (tableCost r m C f * E.p (r+m+2) u) := by
  apply le_of_tendsto (((A.summable E f u j).hasSum.tendsto_sum_nat).norm.const_mul ((1+(j:ℝ))^r))
  refine Eventually.of_forall (fun n => ?_)
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun k _ => A.cell_bound E f u r j k)).trans
    (band_series (mul_nonneg (tableCost_nonneg _ _ A.nonneg f) (apply_nonneg _ _)) n)

theorem IntervalTable.rows_sum (f : TimeTest) (u : D) : Summable (A.row E f u) := by
  apply Summable.of_norm_bounded _
    (square_weight_sum.mul_left (2 * (tableCost 2 m C f * E.p (2+m+2) u)))
  intro j
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact A.row_norm E f u 2 j

theorem IntervalTable.row_band (f : TimeTest) (u : D) (j : ℕ) :
    R.band j (A.row E f u j) = A.row E f u j := by
  unfold IntervalTable.row
  rw [(R.band j).map_tsum (A.summable E f u j)]
  exact tsum_congr fun k => by rw [← ContinuousLinearMap.mul_apply,A.left_entry]

def IntervalTable.total (f : TimeTest) (u : D) : H := ∑' j, A.row E f u j

theorem IntervalTable.band_total (f : TimeTest) (u : D) (j : ℕ) :
    R.band j (A.total E f u) = A.row E f u j := by
  rw [IntervalTable.total,(R.band j).map_tsum (A.rows_sum E f u)]
  rw [tsum_eq_single j]
  · exact A.row_band E f u j
  · intro k hk
    rw [← A.row_band E f u k,R.diagonal,if_neg (Ne.symm hk)]

theorem IntervalTable.total_rapid (f : TimeTest) (u : D) :
    A.total E f u ∈ R.smooth := by
  intro r
  refine ⟨2 * (tableCost r m C f * E.p (r+m+2) u),fun j => ?_⟩
  rw [A.band_total]
  exact A.row_norm E f u r j

#print axioms XuGap.square_weight_sum
#print axioms XuGap.IntervalTable.summable
#print axioms XuGap.IntervalTable.row_norm
#print axioms XuGap.IntervalTable.rows_sum
#print axioms XuGap.IntervalTable.row_band
#print axioms XuGap.IntervalTable.band_total
#print axioms XuGap.IntervalTable.total_rapid

end XuGap
