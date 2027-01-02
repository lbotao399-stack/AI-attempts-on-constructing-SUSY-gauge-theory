import ExactContacts.PairRatio
import ExactContacts.AllWords

/-!
# Linear modulus for the vacuum and the two centred insertions
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap
variable {K : ℝ}
variable {U V : Config n} {r ρ a c L : ℝ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {m : ℝ} {x y : Point n}

omit [NeZero n] in
theorem coordinate_length (i : Slot n) : len (Occupied.unitRow i) = 1 := by
  rw [len,EuclideanSpace.norm_eq,Finset.sum_eq_single i]
  · simp [Occupied.unitRow]
  · intro j _ h
    simp [Occupied.unitRow,Pi.single_eq_of_ne h]
  simp

omit [NeZero n] in
theorem coordinate_price (l : List (Slot n)) :
    Majorana.price (sources l) ≤ Real.exp 1 * ↑(slotCount n) := by
  simp only [Majorana.price,sources,coordinate_length,Finset.prod_const_one,mul_one]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact Nat.cast_le.mpr (by omega)

theorem time_word (l : List (Slot n)) (h : Magnetic.gaugeDensity β U ≠ 0)
    (p : 0 ≤ m) (q : m ≤ 1) :
    ‖Occupied.gaussian (Magnetic.majorana U m) (l.map slot).prod -
      Occupied.gaussian (Magnetic.majorana U 0) (l.map slot).prod‖ ≤
      Real.exp 1 * ↑(slotCount n) * m := by
  rw [←products]
  have b := Majorana.magnetic_words (by norm_num : (-1:ℝ) ≤ 0) p q (sources l) h
  rw [sub_zero] at b
  exact b.trans (mul_le_mul_of_nonneg_right (coordinate_price _) p)

theorem time_empty (h : Magnetic.gaugeDensity β U ≠ 0) (p : 0 ≤ m) (q : m ≤ 1) :
    ‖Occupied.gaussian (Magnetic.majorana U m) 1 -
      Occupied.gaussian (Magnetic.majorana U 0) 1‖ ≤
      Real.exp 1 * ↑(slotCount n) * m := by
  simpa using time_word [] h p q

theorem time_marked (x y : Point n) (h : Magnetic.gaugeDensity β U ≠ 0)
    (p : 0 ≤ m) (q : m ≤ 1) :
    ‖Occupied.gaussian (Magnetic.majorana U m) (mark x * mark y) -
      Occupied.gaussian (Magnetic.majorana U 0) (mark x * mark y)‖ ≤
      4 * (Real.exp 1 * ↑(slotCount n) * m) := by
  let F := Occupied.gaussian (Magnetic.majorana U m) -
    Occupied.gaussian (Magnetic.majorana U 0)
  have a (l : List (Slot n)) : ‖F (l.map slot).prod‖ ≤ Real.exp 1 * ↑(slotCount n) * m :=
    time_word _ h p q
  have t := a [second x,first x,second y,first y]
  have b := a [second x,first x]
  have d := a [second y,first y]
  have w := a []
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,←mul_assoc] at t b d w
  change ‖F (mark x * mark y)‖ ≤ _
  rw [mark,mark,sub_mul,mul_sub,mul_one,one_mul,←mul_assoc,map_sub,map_sub,map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
  linarith only [t,b,d,w]

end ExactContacts.Radial
