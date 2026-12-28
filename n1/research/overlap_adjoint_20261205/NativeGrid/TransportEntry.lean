import BasedLoop

/-!
# Transported coefficient arrays before evaluating the curvature variables
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance fundamental colorBasis)
open XuGap.ActualMagneticSignedPaths (Step)
variable {n : ℕ} [NeZero n]
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_unitaryL colorCoeff colorCoeff_formula)

theorem lie_color (g : SU2) (k : Fin 3) : lieSlot g k = colorCoeff (fundamental g) k := by
  have p := special_paired g
  obtain ⟨u,v,w⟩ := colorCoeff_formula (fundamental g)
  fin_cases k <;> simp [lieSlot,u,v,w,p.1,p.2]

theorem entry_sum (g : SU2) (j : Fin 3) :
    ∑ i, ‖adMatrix g i j‖^2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M j j) (adjoint_unitaryL g)
  change (star (adMatrix g) * adMatrix g) j j = (1:Matrix (Fin 3) (Fin 3) ℂ) j j at e
  rw [Matrix.one_apply_eq,Matrix.mul_apply] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro i _
  change _ = star (adMatrix g i j) * adMatrix g i j
  rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem entry_unit (g : SU2) (i j : Fin 3) : ‖adMatrix g i j‖ ≤ 1 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [one_pow,←entry_sum g j]
  exact Finset.single_le_sum (f := fun k => ‖adMatrix g k j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

structure ColorEntry (n : ℕ) where
  x : Site n
  p : List Step
  i : Fin 3
  j : Fin 3

def ColorEntry.eval (A : Config n) (z : ColorEntry n) :=
  adMatrix (pathProduct A z.p z.x) z.i z.j

def coefficientAt (A : Config n) (z : ℂ) (l : List (ColorEntry n)) : ℂ :=
  z * (l.map (ColorEntry.eval A)).prod

theorem coefficient_norm (A : Config n) (z : ℂ) (l : List (ColorEntry n)) :
    ‖coefficientAt A z l‖ ≤ ‖z‖ := by
  rw [coefficientAt,norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  induction l with
  | nil => simp
  | cons e l h =>
    rw [List.map_cons,List.prod_cons,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h).trans (entry_unit _ _ _)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.lie_color
#print axioms XuGap.MagneticGrid.entry_sum
#print axioms XuGap.MagneticGrid.entry_unit
#print axioms XuGap.MagneticGrid.coefficient_norm
