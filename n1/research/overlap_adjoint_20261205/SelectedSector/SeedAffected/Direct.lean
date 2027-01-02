import SeedAffected.Faces

/-! The direct noise row has three colors at each bond. The direct comparison term at each doubled output uses six coordinates. -/
namespace XuGap.SeedAffected
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualPhysicalRowsBuild851 ActualNativeCurvatureChord851
  ActualFiniteSU2OverlapU01
open scoped Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {c a : ℝ}
    (E : Matrix (I × Fin 3) (I × Fin 3) ℝ)

theorem face_bounds (ha : 0 ≤ a) (row : ∀ p i, ∑ j, |E (p,i) j| ≤ a)
    (col : ∀ j, ∑ p, |E p j| ≤ a) :
    Bounds (faces E c) (Real.sqrt c+a) (3*(Real.sqrt c+a)) :=
  ⟨by positivity,by positivity,face_pos E,face_rows E ha row,face_column E col⟩

omit [Fintype I] in
theorem face_path {p : CC I} {j : I} (h : faces E c p j ≠ 0) :
    p.1 = j ∨ ∃ k, E (p.1,p.2.2) (j,k) ≠ 0 := by
  by_contra! z
  simp [faces,z.1,z.2] at h

def direct {T : Type} (v : ℝ) (p : I × T) (j : I) :=
  if p.1 = j then v else 0

theorem direct_bounds {T : Type} [Fintype T] (hc : 0 ≤ c) :
    Bounds (direct (I := I) (T := T) c) c (Fintype.card T*c) := by
  refine ⟨hc,by positivity,fun _ _ => ?_,fun _ => ?_,fun j => ?_⟩
  · unfold direct
    split <;> positivity
  · simp [direct]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [direct]

theorem direct_read {T : Type} (p : I × T) (x : I → ℝ) :
    read (direct c) x p = c*x p.1 := by
  simp [read,direct,ite_mul]

theorem noise_read (U : I → SU2) (p : BC I) :
    |Real.sqrt c*curvature (U p.1) p.2| ≤
      read (direct (Real.sqrt c)) (fun j => chord (U j)) p := by
  rw [direct_read,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (curvatureAbs _ _) (Real.sqrt_nonneg _)

end
end XuGap.SeedAffected
#print axioms XuGap.SeedAffected.face_bounds
#print axioms XuGap.SeedAffected.face_path
#print axioms XuGap.SeedAffected.direct
#print axioms XuGap.SeedAffected.direct_bounds
#print axioms XuGap.SeedAffected.direct_read
#print axioms XuGap.SeedAffected.noise_read
