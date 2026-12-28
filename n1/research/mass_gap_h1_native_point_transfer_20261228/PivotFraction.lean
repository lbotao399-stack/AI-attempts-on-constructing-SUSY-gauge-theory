import D4Bridge.PivotCover

/-! Control the entry and its conjugate together at a complex pivot. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate Classical
variable {X : Type} (R : Subalgebra ℂ (X → ℂ))

def regularPair (z : X → ℂ) := z ∈ R ∧ (fun x => conj (z x)) ∈ R

variable {R} {z w : X → ℂ}

theorem pair_add (a : regularPair R z) (b : regularPair R w) : regularPair R (z+w) := by
  refine ⟨R.add_mem a.1 b.1,?_⟩
  simp only [Pi.add_apply,map_add]
  exact R.add_mem a.2 b.2

theorem pair_neg (a : regularPair R z) : regularPair R (-z) := by
  refine ⟨R.neg_mem a.1,?_⟩
  simp only [Pi.neg_apply,map_neg]
  exact R.neg_mem a.2

theorem pair_mul (a : regularPair R z) (b : regularPair R w) : regularPair R (z*w) := by
  refine ⟨R.mul_mem a.1 b.1,?_⟩
  simp only [Pi.mul_apply,map_mul]
  exact R.mul_mem a.2 b.2

def absPivot (z : X → ℂ) : X → ℂ := fun x => z x * conj (z x)

theorem abs_mem (a : regularPair R z) : absPivot z ∈ R := R.mul_mem a.1 a.2

theorem pair_inclusion (a : regularPair R z) (b : regularPair R w) :
    regularPair (pivotAlgebra R (absPivot z) (abs_mem a)) w :=
  ⟨pivot_inclusion R _ _ b.1,pivot_inclusion R _ _ b.2⟩

theorem pair_inv (a : regularPair R z) :
    regularPair (pivotAlgebra R (absPivot z) (abs_mem a)) z⁻¹ := by
  constructor
  · refine ⟨1,?_⟩
    rw [pow_one,show absPivot z * z⁻¹ = fun x => conj (z x) from ?_]
    · exact a.2
    funext x
    by_cases e : z x = 0 <;> simp [absPivot,e,mul_right_comm]
  · refine ⟨1,?_⟩
    rw [pow_one,show absPivot z * (fun x => conj ((z⁻¹) x)) = z from ?_]
    · exact a.1
    funext x
    by_cases e : z x = 0 <;> simp [absPivot,e,mul_assoc]

#print axioms XuGap.NativeSchwartz.regularPair
#print axioms XuGap.NativeSchwartz.pair_add
#print axioms XuGap.NativeSchwartz.pair_neg
#print axioms XuGap.NativeSchwartz.pair_mul
#print axioms XuGap.NativeSchwartz.absPivot
#print axioms XuGap.NativeSchwartz.abs_mem
#print axioms XuGap.NativeSchwartz.pair_inclusion
#print axioms XuGap.NativeSchwartz.pair_inv
end XuGap.NativeSchwartz
