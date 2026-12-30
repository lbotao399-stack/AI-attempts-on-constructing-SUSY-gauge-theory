import TwistedVacuum.Linear
import TwistedVacuum.Ket

/-! Second quantization transforms by real orthogonal congruence. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {Q A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [Fintype Q]

omit [NormedAlgebra ℂ A] in
theorem commute_four (f : Q → Q → Q → Q → A) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have hc := Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x y : Q × Q => f x.1 x.2 y.1 y.2)
  simpa only [Fintype.sum_prod_type] using hc

theorem quantize_congr (F : Fermions Q A) (O H : Mat Q) :
    quantize (rebase F O) H = quantize F (O * H * Oᵀ) := by
  simp only [quantize,rebase,blend_mul,Finset.smul_sum,smul_smul]
  rw [commute_four]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    congr 1
    ring

theorem blend_contraction [DecidableEq Q] (O : Mat Q) (h : O * Oᵀ = 1) (U V : Q → A) :
    (∑ i, blend (fun j => O j i) U * blend (fun j => O j i) V) = ∑ i, U i * V i := by
  simp_rw [blend_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have e (k : Q) : (∑ i, O j i * O k i) = if j = k then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using
      congrFun (congrFun h j) k
  simp only [← Finset.sum_smul,e]
  simp [ite_smul]

#print axioms TwistedVacuum.commute_four
#print axioms TwistedVacuum.quantize_congr
#print axioms TwistedVacuum.blend_contraction

end TwistedVacuum
end
