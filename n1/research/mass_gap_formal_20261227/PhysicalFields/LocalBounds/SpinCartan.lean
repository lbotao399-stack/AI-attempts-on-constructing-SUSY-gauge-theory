import LocalBounds.RotationEigen
import LocalBounds.DiagonalTurn
/-! Rank-one compact / diagonal / compact factorization for the spin
group in the same matrix coordinates as the physical action. -/
noncomputable section
open Matrix Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

theorem Compose.rapidity_gram (t : ℝ) :
    (diagonalRapidity t : Mat2)ᴴ * (diagonalRapidity t : Mat2) =
      !![(Real.exp t : ℂ),0;0,(Real.exp (-t) : ℂ)] := by
  have a : Real.exp (t/2) * Real.exp (t/2) = Real.exp t := by
    rw [← Real.exp_add,add_halves]
  have b : Real.exp (-(t/2)) * Real.exp (-(t/2)) = Real.exp (-t) := by
    rw [← Real.exp_add,← neg_add,add_halves]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalRapidity,Matrix.mul_apply,Fin.sum_univ_two,Complex.star_def,
      -Complex.ofReal_exp,← Complex.ofReal_mul,a,b]

theorem Compose.orthogonal_gram (g : SL2)
    (h : ((g : Mat2)ᴴ * (g : Mat2)) 1 0 = 0) :
    ∃ t : ℝ, (g : Mat2)ᴴ * (g : Mat2) =
      (diagonalRapidity t : Mat2)ᴴ * (diagonalRapidity t : Mat2) := by
  let G : Mat2 := (g : Mat2)ᴴ * (g : Mat2)
  have sym : Gᴴ = G := by simp [G]
  have h' : G 0 1 = 0 := by
    change G 1 0 = 0 at h
    rw [← sym,Matrix.conjTranspose_apply,h,star_zero]
  let a : ℝ := Complex.normSq ((g : Mat2) 0 0) + Complex.normSq ((g : Mat2) 1 0)
  have va : G 0 0 = (a : ℂ) := gram_entry _ _
  have det : G.det = 1 := by
    rw [det_mul,det_conjTranspose,SpecialLinearGroup.det_coe,star_one,mul_one]
  rw [Matrix.det_fin_two,h',zero_mul,sub_zero,va] at det
  have pos : 0 < a := by
    have hn : a ≠ 0 := by
      intro z
      rw [z,Complex.ofReal_zero,zero_mul] at det
      exact zero_ne_one det
    exact lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hn.symm
  have vb : G 1 1 = ((a : ℂ))⁻¹ := (eq_inv_of_mul_eq_one_right det)
  refine ⟨Real.log a,?_⟩
  rw [rapidity_gram,Real.exp_neg,Real.exp_log pos,Complex.ofReal_inv]
  change G = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact va
  · exact h'
  · exact h
  · exact vb

theorem Compose.gram_quotient (g d : SL2)
    (h : (g : Mat2)ᴴ * (g : Mat2) = (d : Mat2)ᴴ * (d : Mat2)) :
    g * d⁻¹ ∈ rotationGroup := by
  let u := g * d⁻¹
  have r : (u : Mat2)ᴴ * (u : Mat2) = 1 := by
    unfold u
    rw [SpecialLinearGroup.coe_mul,Matrix.conjTranspose_mul,mul_assoc,
      ← mul_assoc (g : Mat2)ᴴ,h,mul_assoc (d : Mat2)ᴴ,← SpecialLinearGroup.coe_mul,
      mul_inv_cancel,SpecialLinearGroup.coe_one,mul_one,← Matrix.conjTranspose_mul,
      ← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one,conjTranspose_one]
  change (u : Mat2)ᴴ = (↑(u⁻¹) : Mat2)
  calc
    (u : Mat2)ᴴ = (u : Mat2)ᴴ * ((u : Mat2) * (↑(u⁻¹) : Mat2)) := by
      rw [← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one,mul_one]
    _ = _ := by rw [← mul_assoc,r,one_mul]

theorem Compose.spin_cartan (g : SL2) :
    ∃ (k l : SU2) (t : ℝ), g = k.val * diagonalRapidity t * l.val := by
  have sym : ((g : Mat2)ᴴ * (g : Mat2)).IsHermitian := by
    unfold Matrix.IsHermitian
    simp
  obtain ⟨r,hr⟩ := rotation_eigen _ sym
  have zero : ((↑(g*r.val) : Mat2)ᴴ * (↑(g*r.val) : Mat2)) 1 0 = 0 := by
    rw [SpecialLinearGroup.coe_mul,Matrix.conjTranspose_mul,mul_assoc,
      ← mul_assoc (g : Mat2)ᴴ,← mul_assoc]
    exact hr
  obtain ⟨t,ht⟩ := orthogonal_gram _ zero
  refine ⟨⟨_,gram_quotient _ _ ht⟩,r⁻¹,t,?_⟩
  change g = g * r.val * (diagonalRapidity t)⁻¹ * diagonalRapidity t * r.val⁻¹
  group

#print axioms XuGap.Compose.rapidity_gram
#print axioms XuGap.Compose.orthogonal_gram
#print axioms XuGap.Compose.gram_quotient
#print axioms XuGap.Compose.spin_cartan
end XuGap
