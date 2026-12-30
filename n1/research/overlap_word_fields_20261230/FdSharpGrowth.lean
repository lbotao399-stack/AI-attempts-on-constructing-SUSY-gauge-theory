import FdSharpClaim
import GoT.Lib.Point

/-!
# Uniform polynomial cost of translating a four-dimensional test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point

/-- The weighted triangle estimate of GoT.Point.semi_tr with the test dependence retained. -/
theorem translate_single (k n : ℕ) (g : Test) (y : E4) :
    SchwartzMap.seminorm ℂ k n (tr y g) ≤
      2 ^ (k-1) * (SchwartzMap.seminorm ℂ k n g + SchwartzMap.seminorm ℂ 0 n g) *
      (1 + ‖y‖) ^ k := by
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  rw [iter_tr]
  have a : ‖x‖ ^ k ≤ 2 ^ (k-1) * (‖x-y‖ ^ k + ‖y‖ ^ k) := by
    refine le_trans ?_ (add_pow_le (norm_nonneg _) (norm_nonneg _) k)
    gcongr
    simpa using norm_add_le (x-y) y
  have b := SchwartzMap.le_seminorm ℂ k n g (x-y)
  have c := SchwartzMap.le_seminorm ℂ 0 n g (x-y)
  rw [pow_zero,one_mul] at c
  have e1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg y])
  have e2 : ‖y‖ ^ k ≤ (1 + ‖y‖) ^ k := by gcongr; linarith
  calc
    _ ≤ 2 ^ (k-1) * (‖x-y‖ ^ k + ‖y‖ ^ k) * ‖iteratedFDeriv ℝ n g (x-y)‖ := by gcongr
    _ = 2 ^ (k-1) * (‖x-y‖ ^ k * ‖iteratedFDeriv ℝ n g (x-y)‖ +
        ‖y‖ ^ k * ‖iteratedFDeriv ℝ n g (x-y)‖) := by ring
    _ ≤ 2 ^ (k-1) * (SchwartzMap.seminorm ℂ k n g * (1 + ‖y‖) ^ k +
        (1 + ‖y‖) ^ k * SchwartzMap.seminorm ℂ 0 n g) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact b.trans (le_mul_of_one_le_right (by positivity) e1)
      · exact mul_le_mul e2 c (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem translate_cost (S : Finset (ℕ × ℕ)) :
    ∃ (D : ℝ) (M : ℕ) (P : Finset (ℕ × ℕ)), 0 ≤ D ∧
      ∀ (g : Test) (y : E4), sn S (tr y g) ≤ D * sn P g * (1 + ‖y‖) ^ M := by
  let M := S.sup Prod.fst
  let P := S ∪ S.image (fun i => (0,i.2))
  refine ⟨2 ^ M * 2,M,P,by positivity,fun g y => ?_⟩
  have t : 0 ≤ sn P g := apply_nonneg _ _
  have j : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine Seminorm.finset_sup_apply_le (by positivity) fun i hi =>
    (translate_single i.1 i.2 g y).trans ?_
  have b : i.1 ≤ M := Finset.le_sup (f := Prod.fst) hi
  have k : SchwartzMap.seminorm ℂ i.1 i.2 g ≤ sn P g :=
    Finset.le_sup (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.mem_union_left _ hi) g
  have n : SchwartzMap.seminorm ℂ 0 i.2 g ≤ sn P g :=
    Finset.le_sup (f := schwartzSeminormFamily ℂ E4 ℂ)
      (Finset.mem_union_right S (Finset.mem_image_of_mem (fun i : ℕ × ℕ => (0,i.2)) hi)) g
  rw [mul_assoc (2 ^ M) 2, two_mul]
  exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans b))
    (add_le_add k n) (by positivity) (by positivity)) (pow_le_pow_right₀ j b)
    (by positivity) (by positivity)

#print axioms FieldReconstruction.translate_single
#print axioms FieldReconstruction.translate_cost
end FieldReconstruction
