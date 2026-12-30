import DmPoly
import DmClaim

/-!
# The sesquilinear kernel of a local functional
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

variable {F : localPoly T →ₗ[ℂ] ℂ} {c : ℝ}

def ker (s : Seed T) (F : localPoly T →ₗ[ℂ] ℂ) (A B : localPoly T) : ℂ :=
  F (times (rev s A) B)

theorem add_l (s : Seed T) (F : localPoly T →ₗ[ℂ] ℂ) (A B C : localPoly T) :
    ker s F (A+B) C = ker s F A C + ker s F B C := by
  unfold ker
  rw [← map_add,rev_add]
  exact congrArg F (Subtype.ext (add_mul (rev s A).val (rev s B).val C.val))

theorem smul_l (s : Seed T) (F : localPoly T →ₗ[ℂ] ℂ) (a : ℂ) (A B : localPoly T) :
    ker s F (a • A) B = conj a * ker s F A B := by
  unfold ker
  rw [rev_scale,← smul_eq_mul,← map_smul]
  exact congrArg F (Subtype.ext (smul_mul_assoc _ _ _))

def row (s : Seed T) (F : localPoly T →ₗ[ℂ] ℂ) (A : localPoly T) : localPoly T →ₗ[ℂ] ℂ where
  toFun B := ker s F A B
  map_add' B C := by
    unfold ker
    rw [← map_add]
    exact congrArg F (Subtype.ext (mul_add (rev s A).val B.val C.val))
  map_smul' a B := by
    change F (times _ _) = a • F (times _ _)
    rw [← map_smul]
    exact congrArg F (Subtype.ext (mul_smul_comm _ _ _))

theorem quad (s : Seed T) (h : Domination T F c) (A : localPoly T) :
    (ker s F A A).im = 0 ∧ 0 ≤ (ker s F A A).re ∧
      (ker s F A A).re ≤ c * ‖vac T A‖ ^ 2 :=
  h A (rev s A) (rev_adj s A) _ rfl

#print axioms DominatedState.ker
#print axioms DominatedState.add_l
#print axioms DominatedState.smul_l
#print axioms DominatedState.row
#print axioms DominatedState.quad
end DominatedState
