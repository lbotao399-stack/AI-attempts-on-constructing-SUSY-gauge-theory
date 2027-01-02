import TargetThinQuotient.Root

/-! Both polynomials are written in a single finite list of words, padding coefficients with zero where needed. This preserves the order in the torus positivity law. -/

namespace TargetThinVolume
noncomputable section
open Filter Topology TargetReconstruction TargetGenerationWords TargetThinQuotient
open scoped ComplexConjugate BigOperators
open TargetReconstruction.Periodic
variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℕ → ℝ}
  {S : ℕ → Word V → ℂ} {o : Ops V} {n : ℕ} {i : ℕ}
def matrix (M : Fin n → Fin n → ℂ) (c b : Fin n → ℂ) : ℂ :=
  ∑ k, ∑ j, conj (c k) * b j * M k j

def mix (c b : Fin n → ℂ) (x y : ℂ) (k : Fin n) : ℂ := x * c k + y * b k

theorem blend (M : Fin n → Fin n → ℂ) (c b : Fin n → ℂ) (x y : ℂ) :
    matrix M (mix c b x y) (mix c b x y) =
      star x * x * matrix M c c + star x * y * matrix M c b +
      star y * x * matrix M b c + star y * y * matrix M b b := by
  simp only [matrix,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mix,map_add,map_mul,RCLike.star_def]
  ring

end
end TargetThinVolume

#print axioms TargetThinVolume.matrix
#print axioms TargetThinVolume.mix
#print axioms TargetThinVolume.blend
