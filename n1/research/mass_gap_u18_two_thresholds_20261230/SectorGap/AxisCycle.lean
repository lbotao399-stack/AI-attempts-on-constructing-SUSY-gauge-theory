import SectorGap.AxisSpin
import SectorGap.AxisMatrix

/-!
# The three-cycle in the stabilizer of the time axis

The left spinor matrix is the unit quaternion (1−i−j−k)/2. The
right spinor matrix is its complex conjugate.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Complex Matrix LatticeDag.Charges

def cycleA : SL2 := ⟨!![(1+I)/2,(1+I)/2;(-1+I)/2,(1-I)/2], by
  norm_num [Matrix.det_fin_two,Complex.ext_iff,div_eq_mul_inv,Complex.inv_re,Complex.inv_im,
    Complex.normSq_apply]⟩

def cycleB : SL2 := ⟨!![(1-I)/2,(1-I)/2;(-1-I)/2,(1+I)/2], by
  norm_num [Matrix.det_fin_two,Complex.ext_iff,div_eq_mul_inv,Complex.inv_re,Complex.inv_im,
    Complex.normSq_apply]⟩

theorem cycle_left : cycleA.1 = box2 ((1+I)/2) ((1+I)/2) ((-1+I)/2) ((1-I)/2) := rfl
theorem cycle_right : cycleB.1 = box2 ((1-I)/2) ((1-I)/2) ((-1-I)/2) ((1+I)/2) := rfl

set_option maxHeartbeats 800000 in
theorem cycle_still : Still cycleA cycleB := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff,cycle_left,box2_star,box2_mul,box2_one]
    apply box2_eq <;> norm_num [map_ofNat,Complex.ext_iff]
  · rw [Matrix.mem_unitaryGroup_iff,cycle_right,box2_star,box2_mul,box2_one]
    apply box2_eq <;> norm_num [map_ofNat,Complex.ext_iff]
  · rw [cycle_left,cycle_right,box2_trans,box2_mul,box2_one]
    apply box2_eq <;> norm_num [Complex.ext_iff]

set_option maxHeartbeats 1000000 in
theorem cycle_spin (μ : Fin 4) :
    turn cycleA cycleB μ = ![tm 0,tm 2,tm 3,tm 1] μ := by
  apply intertwine cycle_still
  obtain ⟨a,b,c,d⟩ := box2_tm
  rw [cycle_left]
  fin_cases μ
  · change tm 0 * _ = _ * tm 0
    rw [a,box2_mul,box2_mul]
    apply box2_eq <;> simp
  · change tm 1 * _ = _ * tm 2
    rw [b,c,box2_mul,box2_mul]
    apply box2_eq <;> norm_num [Complex.ext_iff]
  · change tm 2 * _ = _ * tm 3
    rw [c,d,box2_mul,box2_mul]
    apply box2_eq <;> norm_num [Complex.ext_iff]
  · change tm 3 * _ = _ * tm 1
    rw [d,b,box2_mul,box2_mul]
    apply box2_eq <;> norm_num [Complex.ext_iff]

theorem cycle_vec {T : Theory} (c : ChiralLabelsT T) (μ) :
    T.rot (cycleA,cycleB) (T.R μ) = ![T.R 0,T.R 3,T.R 1,T.R 2] μ := by
  apply vec c
  intro a b
  rw [Theory.bi, Fin.sum_univ_four, Fin.sum_univ_four,
    cycle_spin 0, cycle_spin 1, cycle_spin 2, cycle_spin 3]
  change tm 0 a b • T.R 0 + tm 2 a b • T.R 1 + tm 3 a b • T.R 2 + tm 1 a b • T.R 3 =
    tm 0 a b • T.R 0 + tm 1 a b • T.R 3 + tm 2 a b • T.R 1 + tm 3 a b • T.R 2
  abel

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.cycle_still
#print axioms SectorGap.AxisTest.cycle_spin
#print axioms SectorGap.AxisTest.cycle_vec
