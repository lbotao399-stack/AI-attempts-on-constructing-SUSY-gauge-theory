import TwistedVacuum.Reframe

/-! Change variables in the two finite sums of second quantization. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable {P : Type} (F : Fermions P A) (e : P ≃ Q) (w : P → ℂ)
variable [Fintype Q] [Fintype P]

def changed (e : P ≃ Q) (w : P → ℂ) (M : Matrix Q Q ℂ) : Matrix P P ℂ :=
  fun i j => conj (w i) * M (e i) (e j) * w j

theorem quantize_change (M : Matrix Q Q ℂ) :
    quantize (inFrame F e w) M = quantize F (changed e w M) := by
  unfold quantize
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [frame_create,frame_remove,smul_mul_assoc,mul_smul_comm,smul_smul,changed]
  congr 1
  ring

omit [Fintype P] [Fintype Q] in
theorem changed_star (M : Matrix Q Q ℂ) (h : star M = M) :
    star (changed e w M) = changed e w M := by
  ext i j
  have em : conj (M (e j) (e i)) = M (e i) (e j) :=
    congrFun (congrFun h (e i)) (e j)
  simp only [Matrix.star_apply,Complex.star_def,changed,map_mul,starRingEnd_self_apply,em]
  ring

#print axioms TwistedVacuum.changed
#print axioms TwistedVacuum.quantize_change
#print axioms TwistedVacuum.changed_star

end TwistedVacuum
end
