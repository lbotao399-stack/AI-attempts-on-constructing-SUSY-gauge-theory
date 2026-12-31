import PatchGap.Objective
import PatchGap.Linearize

/-! Vary one site by left multiplication in each of the three physical directions. Incoming and outgoing terms have opposite signs before path reversal. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

variable [DecidableEq S]

def changeFrame (h : S → SU2) (i : S) (c : Fin 3) (t : ℝ) (x : S) :=
  (if x = i then HeldChart.link (Pi.single c t) else 1) * h x

omit [Fintype S] in
theorem frame_zero (h : S → SU2) (i : S) (c : Fin 3) : changeFrame h i c 0 = h := by
  funext x
  simp [changeFrame,HeldChart.link_zero]

omit [Fintype S] in
theorem change_factor (c : Fin 3) (i x : S) : HasDerivAt (fun t : ℝ =>
    fundamental (if x = i then HeldChart.link (Pi.single c t) else 1))
    (if x = i then colorBasis c else 0) 0 := by
  by_cases e : x = i
  · simp only [if_pos e,HeldChart.link_value,single_lie]
    exact exp_at _
  simp only [if_neg e]
  exact hasDerivAt_const _ _

omit [Fintype S] in
theorem energy_pair (M : Pairs S) (h : S → SU2) (c : Fin 3) (i x y : S) :
    HasDerivAt (fun t : ℝ => 1-scalar (dressed M (changeFrame h i c t) x y))
      ((if x = i then coord c (dressed M h x y) else 0) -
       (if y = i then coord c (dressed M h x y) else 0)) 0 := by
  let f := fun x (t : ℝ) => fundamental (if x = i then HeldChart.link (Pi.single c t) else 1)
  have b (t : ℝ) : dressed M (changeFrame h i c t) x y =
      f x t * dressed M h x y * star (f y t) := by
    simp only [f,changeFrame,dressed,wrap,fund_mul,star_mul,mul_assoc]
  simp only [b]
  have z (j : S) : f j 0 = 1 := by simp [f,HeldChart.link_zero,fund_one]
  have d (j : S) : HasDerivAt (f j) (if j = i then colorBasis c else 0) 0 :=
    change_factor c i j
  have a := ((d x).mul_const (dressed M h x y)).fun_mul (star_line (d y))
  rw [z,z,star_one,mul_one,one_mul] at a
  have q := (scalar.hasFDerivAt.comp_hasDerivAt _ a).const_sub (1:ℝ)
  have e : -(scalar ((if x = i then colorBasis c else 0)*dressed M h x y +
      dressed M h x y * star (if y = i then colorBasis c else 0))) =
      (if x = i then coord c (dressed M h x y) else 0) -
      (if y = i then coord c (dressed M h x y) else 0) := by
    rw [map_add,scalar_cyclic (dressed _ _ _ _)]
    split_ifs <;> simp [colorBasis_skew,scalar_color]
  rw [← e]
  exact q

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.changeFrame
#print axioms XuGap.PatchGap.frame_zero
#print axioms XuGap.PatchGap.change_factor
#print axioms XuGap.PatchGap.energy_pair
