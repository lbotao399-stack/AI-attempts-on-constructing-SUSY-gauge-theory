import WtEnd

/-!
# Adjoints, products and vacuum evaluation inside the local algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
namespace DominatedState
variable {T : Theory}

def vac (T : Theory) : localPoly T →ₗ[ℂ] T.H where
  toFun A := (A.val T.Ω : T.H)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def times (A B : localPoly T) : localPoly T := ⟨A.val * B.val,mul_poly A.2 B.2⟩

def rev (s : Seed T) (A : localPoly T) : localPoly T :=
  ⟨(dual s A.2).choose,(dual s A.2).choose_spec.1⟩

theorem rev_adj (s : Seed T) (A : localPoly T) : IsAdj A.val (rev s A).val :=
  (dual s A.2).choose_spec.2

theorem rev_add (s : Seed T) (A B : localPoly T) : rev s (A+B) = rev s A + rev s B := by
  apply Subtype.ext
  apply (rev_adj s (A+B)).unique
  intro v w
  simp only [Submodule.coe_add,LinearMap.add_apply,inner_add_right,inner_add_left,
    rev_adj s A v w,rev_adj s B v w]

theorem rev_scale (s : Seed T) (a : ℂ) (A : localPoly T) : rev s (a • A) = conj a • rev s A :=
  Subtype.ext ((rev_adj s (a • A)).unique ((rev_adj s A).smul a))

theorem dense_vac (s : Seed T) : DenseRange (vac T) := by
  intro v
  refine closure_mono ?_ (dense s v)
  rintro _ ⟨w,rfl⟩
  exact ⟨⟨chooseWord T w,choose_mem T w⟩,congrArg Subtype.val (choose_act T w)⟩

#print axioms DominatedState.vac
#print axioms DominatedState.times
#print axioms DominatedState.rev
#print axioms DominatedState.rev_adj
#print axioms DominatedState.rev_add
#print axioms DominatedState.rev_scale
#print axioms DominatedState.dense_vac
end DominatedState
