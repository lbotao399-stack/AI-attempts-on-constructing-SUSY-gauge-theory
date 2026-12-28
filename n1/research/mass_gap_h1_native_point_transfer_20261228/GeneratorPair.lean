import D4Bridge.PhysicalStress

/-! Recover the symmetric generators on the common smooth domain
from the superalgebra. No extension of a product to all of H is used. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H}

theorem real_two : conj (2:ℂ) = 2 := by
  rw [show (2:ℂ) = 1 + 1 by norm_num,map_add,map_one]

theorem momentum_slot (S : Superalgebra D) (i j : Fin 2) :
    CoreAdjoint (bispinor S.P i j) (bispinor S.P j i) := by
  have a : CoreAdjoint (S.Q i) (S.bar i) := S.adj i
  have b : CoreAdjoint (S.bar j) (S.Q j) := S.adj_bar j
  have h := ((a.mul b).add (b.mul a)).factor (1/2)
  rw [S.mixed,S.mixed,smul_smul,smul_smul,
    show conj (1/2:ℂ) = 1/2 by rw [map_div₀,map_one,real_two],show (1/2:ℂ)*2 = 1 by norm_num,one_smul,one_smul] at h
  exact h

theorem reversed_pair {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (a : ℂ) (x y : Y) :
    (-a) • (y - x) = a • (x - y) := by rw [neg_smul,← smul_neg,neg_sub]

theorem momentum_pair (S : Superalgebra D) (j : Fin 4) : CoreAdjoint (S.P j) (S.P j) := by
  rw [← pauliRead_bispinor S.P j]
  have a := momentum_slot S 0 0
  have b := momentum_slot S 1 1
  have c := momentum_slot S 0 1
  have d := momentum_slot S 1 0
  fin_cases j
  · simpa [real_two,pauliRead] using (a.add b).factor (1/2)
  · simpa [real_two,pauliRead,add_comm] using (c.add d).factor (1/2)
  · have k := (c.sub d).factor (Complex.I/2)
    rw [map_div₀,Complex.conj_I,real_two,neg_div,reversed_pair] at k
    simpa [pauliRead] using k
  · simpa [real_two,pauliRead] using (a.sub b).factor (1/2)

theorem raised_pair [CompleteSpace H] {R : UnitResolution H} {ι : Type*}
    (F : ContinuumFields R ι) (j : Fin 4) : CoreAdjoint (F.raisedP j) (F.raisedP j) := by
  have h := momentum_pair F.susy j
  unfold ContinuumFields.raisedP
  split
  · exact h
  · intro x y
    rw [LinearMap.neg_apply,LinearMap.neg_apply,inner_neg_left,inner_neg_right,h]

#print axioms XuGap.NativeSchwartz.real_two
#print axioms XuGap.NativeSchwartz.momentum_slot
#print axioms XuGap.NativeSchwartz.reversed_pair
#print axioms XuGap.NativeSchwartz.momentum_pair
#print axioms XuGap.NativeSchwartz.raised_pair
end XuGap.NativeSchwartz
