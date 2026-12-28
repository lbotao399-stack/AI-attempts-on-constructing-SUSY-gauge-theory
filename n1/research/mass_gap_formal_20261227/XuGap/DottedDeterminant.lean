import XuGap.SpinColumnNorm

/-!
# The oriented dotted frame

With the retained column first, the complementary supercharge
acts on the retained one with the usual determinant, in the order
bar one after bar zero.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {u v d z y : WeylPair}

def dottedDet (d z : WeylPair) := d 0*z 1 - d 1*z 0

def oppositeColumn (u : WeylPair) : WeylPair := ![-u 1,u 0]

theorem oppositeColumn_unit (h : spinRay u 0 = 1) :
    spinRay (conj (oppositeColumn u)) 0 = 1 := by
  rw [spinRay_time] at h ⊢
  simpa [oppositeColumn,add_comm] using h

theorem oppositeColumn_det (h : spinRay u 0 = 1) :
    dottedDet (conj u) (oppositeColumn u) = 1 := by
  rw [spinRay_time] at h
  change conj (u 0)*u 0 - conj (u 1)*(-u 1) = 1
  rw [mul_neg,sub_neg_eq_add,mul_comm,mul_comm (conj _),
    Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,h,Complex.ofReal_one]

theorem dotted_resolution (h : dottedDet d z = 1) (y : WeylPair) :
    y = dottedDet y z • d + dottedDet d y • z := by
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold dottedDet at *
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · linear_combination - y 0 * h
  · linear_combination - y 1 * h

theorem HookFrame.dotted_pair (R : HookFrame V) (d z : WeylPair) (v : V) :
    R.q z (R.q d v) = dottedDet d z • R.bar 1 (R.bar 0 v) := by
  have e (i : Fin 2) : R.bar i (R.bar i v) = 0 := by
    have h := R.square i i v
    rw [← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  simp only [HookFrame.q,spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,e,
    dottedDet,eq_neg_of_add_eq_zero_left (R.square 0 1 v)]
  module

theorem HookFrame.polar_direction (R : HookFrame V) (s : V) (u d : WeylPair) :
    R.direction s u d = spinEval u (fun i => R.p i d s) := by
  simp [HookFrame.direction,HookFrame.p,spinColumn,spinEval]

#print axioms XuGap.oppositeColumn_unit
#print axioms XuGap.oppositeColumn_det
#print axioms XuGap.dotted_resolution
#print axioms XuGap.HookFrame.dotted_pair
#print axioms XuGap.HookFrame.polar_direction

end XuGap
