import TargetShortDistance.Expand

/-! Contractions of the charged plane and their free factorization. -/

namespace TargetReconstruction.ShortTest
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {j : (Field → ℂ) →ₗ[ℂ] V}

open scoped ComplexOrder

abbrev Array2 := IJ → ℂ
abbrev Array4 := IJ → IJ → ℂ

def contraction (v : Row) (a : Array2) := ∑ u, coeff v u * a u

def both (v : Row) (a : Array4) := ∑ u, ∑ t, (conj (coeff v u) * coeff v t) * a u t

def separate (a : Array2) : Array4 := fun u t => conj (a u) * a t

theorem factorize (v : Row) (a : Array2) :
    both v (separate a) = ((‖contraction v a‖^2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm (contraction v a)]
  rw [both,contraction,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum,map_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold separate
  ring

def gram (a : Array2) : Plane := Matrix.of fun i k => a (i,k)

theorem rank {a : Array2} (d : (gram a).PosDef) {v : Row} (h : v ≠ 0) :
    contraction v a ≠ 0 := by
  have e : contraction v a = star v ⬝ᵥ (gram a).mulVec v := by
    rw [contraction,Fintype.sum_prod_type]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_apply,dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change conj (v i) * v k * a (i,k) = conj (v i) * (a (i,k) * v k)
    ring
  rw [e]
  exact (d.dotProduct_mulVec_pos h).ne'

end
end TargetReconstruction.ShortTest
