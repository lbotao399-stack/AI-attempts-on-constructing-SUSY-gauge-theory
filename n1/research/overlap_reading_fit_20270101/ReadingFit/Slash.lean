import ReadingFit.Cliff

/-! Off-diagonal products cancel on finite subsets of axes. No choice of chiral basis beyond the actual donor matrices is required. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
namespace ReadingFit

def slash (u : Vector4) : SpinMat := ∑ μ, (u μ : ℂ) • vertex μ

theorem slash_adj (u : Vector4) : star (slash u) = slash u := by
  simp [slash,star_sum,star_smul,vertex_star]

theorem slash_grade (u : Vector4) : slash u * gradingSpin = -(gradingSpin * slash u) := by
  simp only [slash,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    vertex_grade,smul_neg,Finset.sum_neg_distrib]

theorem anti_sum (u : Vector4) (μ : Fin 4) (s : Finset (Fin 4)) (h : μ ∉ s) :
    vertex μ * (∑ ν ∈ s, (u ν : ℂ) • vertex ν) =
       -((∑ ν ∈ s, (u ν : ℂ) • vertex ν) * vertex μ) := by
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν a => ?_
  rw [mul_smul_comm,smul_mul_assoc,vertex_cross μ ν (fun e => h (e.symm ▸ a)),smul_neg]

theorem partial_sq (u : Vector4) (s : Finset (Fin 4)) :
    (∑ μ ∈ s, (u μ : ℂ) • vertex μ) * (∑ μ ∈ s, (u μ : ℂ) • vertex μ) =
      (∑ μ ∈ s, (u μ:ℂ)^2) • (1 : SpinMat) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert μ s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,add_mul,mul_add,mul_add,ih,smul_mul_assoc,
      mul_smul_comm,smul_smul,vertex_sq,smul_mul_assoc,anti_sum _ _ _ h,mul_smul_comm,
      smul_neg,add_smul,pow_two]
    abel

theorem slash_sq (u : Vector4) : slash u * slash u = (sq u:ℂ) • (1 : SpinMat) := by
  rw [slash,partial_sq]
  simp only [sq,Complex.ofReal_sum,Complex.ofReal_pow]

end ReadingFit

#print axioms ReadingFit.slash_adj
#print axioms ReadingFit.slash_grade
#print axioms ReadingFit.anti_sum
#print axioms ReadingFit.partial_sq
#print axioms ReadingFit.slash_sq
