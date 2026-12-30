import TwistedVacuum.Channel
import TwistedVacuum.Edges

/-! The entire negative-to-positive Wilson block on the actual pasted gauge configurations. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {a μ : Fin 4} {x y : Site n}

theorem cut_formula (hn : EvenBox n) (S : Axes) (U V : Config n) (hx : low a x) (hy : low a y) :
    siteBlock (reflect a x) y (mixed S (paste a U V)) =
      (if y = x ∧ last a (reflect a x) then matrixCut S a true else 0) +
      (if y = x ∧ middle a y then matrixCut S a false else 0) := by
  have neq : y ≠ reflect a x := by
    rintro rfl
    exact reflected_high hn hx hy
  rw [block_formula,if_neg neq,smul_zero,zero_add,Finset.sum_eq_single a]
  · rw [segment]
    congr 1
    · by_cases e : y = advance (reflect a x) a
      · have h := (out_cross hn hx hy).mp e
        rw [if_pos e,if_pos h,last_color a S U V h.2,term_diagonal]
      · rw [if_neg e,if_neg (mt (out_cross hn hx hy).mpr e)]
    · by_cases e : reflect a x = advance y a
      · have h := (in_cross hn hx hy).mp e
        have hd : diagonal S a false = 1 := by
          ext i j
          simp [diagonal,seamCoeff,thermalSign,Matrix.diagonal_apply,Matrix.one_apply]
        rw [if_pos e,if_pos h,middle_color hn a S U V h.2,star_one,← term_diagonal,hd]
        simp [parity]
      · rw [if_neg e,if_neg (mt (in_cross hn hx hy).mpr e)]
  · intro μ _ h
    obtain ⟨h₁,h₂⟩ := no_cross hn hx hy h
    rw [segment,if_neg h₁,if_neg h₂,add_zero]
  · simp

theorem cut_columns (hn : EvenBox n) (S : Axes) (U V : Config n)
    (hx : low a x) (hy : low a y) (i j : Local) :
    mixed S (paste a U V) (reflect a x,i) (y,j) =
      (if y = x ∧ last a (reflect a x) then
        -∑ l : Local, (fiberSpin (rotateSpin a) * columnMap a true) i l *
          seamCoeff S a true l.2 * conj (columnMap a true j l) else 0) +
      (if y = x ∧ middle a y then
        -∑ l : Local, (fiberSpin (rotateSpin a) * columnMap a false) i l *
          seamCoeff S a false l.2 * conj (columnMap a false j l) else 0) := by
  change siteBlock (reflect a x) y (mixed S (paste a U V)) i j = _
  rw [cut_formula hn S U V hx hy,Matrix.add_apply]
  split_ifs <;> simp only [channel_sum,Matrix.zero_apply]

#print axioms TwistedVacuum.cut_formula
#print axioms TwistedVacuum.cut_columns

end TwistedVacuum
end
