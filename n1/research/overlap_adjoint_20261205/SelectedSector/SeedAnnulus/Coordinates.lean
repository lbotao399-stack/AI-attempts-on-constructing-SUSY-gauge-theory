import SeedAnnulus.Data

/-! The mismatch is quadratic in patch size, while the defect applied to the very same clipped carry has one patch-size power and one threshold power. -/
namespace XuGap.SeedAnnulus
noncomputable section
open scoped BigOperators

open ActualSixPhysicalRows851 ActualOwnerMismatchDefectPrice851 Matrix
open scoped Matrix
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq C]
    {L u ε t : ℝ} (D : Rows F B C K)
variable {q : C} (Q : Patch D q L u ε) (hl : 1 ≤ L) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (he : 0 ≤ ε) (ht : 0 ≤ t)
    (bound : ∀ j, |carry D j| ≤ L*t)

include Q hl hu hu' he in
theorem mismatch (i : Fin 2) (a : Fin 3) :
    |(D.Mᵀ *ᵥ eAll D) (q,i,a) - D.coarse (q,i,a)| ≤ 3*L^2*(u^2+ε) :=
  linear (Q.first i a) hl hu hu' he Q.linear (Q.input i a) (Q.output i a)
    (congrFun Q.base.exactRow _)

include Q hl hu he ht bound in
theorem defect (i : Fin 2) (a : Fin 3) :
    |(defectMatrix D *ᵥ carry D) (q,i,a)| ≤ 4*L^3*(u+ε)*t := by
  have h := zero_le_one.trans hl
  have m := gram (Q.first i a) h hu he ht bound
  have n := gram (Q.second i a) h hu he ht bound
  have e : defectMatrix D =
      (Q.base.Mᵀ*Q.base.M-D.Mᵀ*D.M) + (Q.base.Nᵀ*Q.base.N-D.Nᵀ*D.N) := by
    unfold defectMatrix
    rw [← Q.base.sum]
    abel
  rw [e,add_mulVec,sub_mulVec,sub_mulVec,Pi.add_apply,Pi.sub_apply,Pi.sub_apply]
  rw [abs_sub_comm] at m n
  exact (abs_add_le _ _).trans ((add_le_add m n).trans_eq (by ring))

theorem six {a b : Fin 2 → Fin 3 → ℝ} {P R : ℝ} (hp : 0 ≤ P)
    (h : ∀ i c, |a i c| ≤ P) (g : ∀ i c, |b i c| ≤ R) :
    |∑ i, ∑ c, a i c*b i c| ≤ 6*P*R := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have e : (∑ _i : Fin 2, ∑ _c : Fin 3, P*R) = 6*P*R := by simp; ring
  rw [← e]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro c _
  rw [abs_mul]
  exact mul_le_mul (h i c) (g i c) (abs_nonneg _) hp

end
end XuGap.SeedAnnulus
#print axioms XuGap.SeedAnnulus.mismatch
#print axioms XuGap.SeedAnnulus.defect
#print axioms XuGap.SeedAnnulus.six
