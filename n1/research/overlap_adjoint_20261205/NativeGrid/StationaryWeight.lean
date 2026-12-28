import StationaryCharge

/-!
# Spin averaging preserves the two weighted bounds
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeStationaryGraph
open XuGap.ActualNativeBandSpinReality (spinSign spinSign_sq)
open XuGap.ActualNativeQOperatorReality (spinSign_rev)
open XuGap.ActualMagneticGraphBound
variable {n : ℕ} [NeZero n] {c g : ℝ} {G : Matrix (FullIndex n) (FullIndex n) ℂ}
open XuGap.ActualNativeTorusWeight (torusWeight_ge)

theorem average_row (hc : 0 ≤ c) (r : rowBound (stationaryWeight n c) G g) :
    rowBound (stationaryWeight n c) (spinAverage G) g := by
  intro i
  have e := Equiv.sum_comp (revSlots n)
    (fun j => stationaryWeight n c (jRev i) j * ‖G (jRev i) j‖)
  calc
    _ ≤ ∑ j, (stationaryWeight n c i j * ‖G i j‖ +
        stationaryWeight n c (jRev i) (jRev j) * ‖G (jRev i) (jRev j)‖)/2 := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      refine (mul_le_mul_of_nonneg_left (average_norm (G:=G) i j)
        (zero_le_one.trans (torusWeight_ge n c hc i.1 j.1))).trans_eq ?_
      change stationaryWeight n c i j * _ = _
      rw [←show stationaryWeight n c i j = stationaryWeight n c (jRev i) (jRev j) from rfl,
        ←mul_div_assoc,mul_add]
    _ ≤ g := by
      rw [←Finset.sum_div,Finset.sum_add_distrib]
      have b : ∑ j, stationaryWeight n c (jRev i) (jRev j) * ‖G (jRev i) (jRev j)‖ ≤ g :=
        e.trans_le (r (jRev i))
      linarith only [b,r i]

theorem average_col (hc : 0 ≤ c) (r : colBound (stationaryWeight n c) G g) :
    colBound (stationaryWeight n c) (spinAverage G) g := by
  intro j
  have e := Equiv.sum_comp (revSlots n)
    (fun i => stationaryWeight n c i (jRev j) * ‖G i (jRev j)‖)
  calc
    _ ≤ ∑ i, (stationaryWeight n c i j * ‖G i j‖ +
        stationaryWeight n c (jRev i) (jRev j) * ‖G (jRev i) (jRev j)‖)/2 := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      refine (mul_le_mul_of_nonneg_left (average_norm (G:=G) i j)
        (zero_le_one.trans (torusWeight_ge n c hc i.1 j.1))).trans_eq ?_
      change stationaryWeight n c i j * _ = _
      rw [←show stationaryWeight n c i j = stationaryWeight n c (jRev i) (jRev j) from rfl,
        ←mul_div_assoc,mul_add]
    _ ≤ g := by
      rw [←Finset.sum_div,Finset.sum_add_distrib]
      have b : ∑ i, stationaryWeight n c (jRev i) (jRev j) * ‖G (jRev i) (jRev j)‖ ≤ g :=
        e.trans_le (r (jRev j))
      linarith only [b,r j]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.average_row
#print axioms XuGap.MagneticGrid.average_col
