import SeedAffected.Price

/-! The absolute direct entry is supported at its own plaquette. In the transported branch retain all three input colors of the actual truncated matrix. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowsBuild851 ActualNativeCurvatureChord851
  ActualFiniteSU2OverlapU01
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {c a : ℝ}
    (E : Matrix (I × Fin 3) (I × Fin 3) ℝ)

def faces (c : ℝ) (p : CC I) (j : I) :=
  if p.2.1 = 0 then (if p.1 = j then Real.sqrt c else 0)
  else ∑ i : Fin 3, |E (p.1,p.2.2) (j,i)|

omit [Fintype I] in
theorem face_pos (p : CC I) (j : I) : 0 ≤ faces E c p j := by
  unfold faces
  split
  · split <;> positivity
  exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem face_read (U : I → SU2) (p : CC I) :
    |if p.2.1 = 0 then Real.sqrt c*curvature (U p.1) p.2.2
      else (E *ᵥ fun q => curvature (U q.1) q.2) (p.1,p.2.2)| ≤
    read (faces E c) (fun j => chord (U j)) p := by
  by_cases h : p.2.1 = 0
  · simp only [read,faces,h,if_true,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,abs_mul,abs_of_nonneg (Real.sqrt_nonneg c)]
    exact mul_le_mul_of_nonneg_left (curvatureAbs _ _) (Real.sqrt_nonneg _)
  rw [if_neg h,Matrix.mulVec,dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [read,faces,h,if_false,Finset.sum_mul,abs_mul]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (curvatureAbs (U j) i) (abs_nonneg _)

theorem face_rows (ha : 0 ≤ a) (row : ∀ p i, ∑ j, |E (p,i) j| ≤ a) (p : CC I) :
    ∑ j, faces E c p j ≤ Real.sqrt c+a := by
  by_cases h : p.2.1 = 0
  · simp [faces,h,ha]
  simp only [faces,h,if_false]
  rw [← Fintype.sum_prod_type']
  exact (row p.1 p.2.2).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

theorem face_column (col : ∀ j, ∑ p, |E p j| ≤ a) (j : I) :
    ∑ p, faces E c p j ≤ 3*(Real.sqrt c+a) := by
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,faces,if_true,show (1 : Fin 2) ≠ 0 by decide,if_false]
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ (α := I))
    (f := fun p (_ : Fin 3) => if p = j then Real.sqrt c else 0)]
  have h (k : Fin 3) := col (j,k)
  simp only [Fintype.sum_prod_type] at h
  have b := Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)
  rw [Finset.sum_comm] at b
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin 3))
    (t := Finset.univ (α := Fin 3)) (f := fun k i => |E (_,i) (j,k)|)] at b
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at b ⊢
  linarith only [b]

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.faces
#print axioms XuGap.SeedAffected.face_pos
#print axioms XuGap.SeedAffected.face_read
#print axioms XuGap.SeedAffected.face_rows
#print axioms XuGap.SeedAffected.face_column
