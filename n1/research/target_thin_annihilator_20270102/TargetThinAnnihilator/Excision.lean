import TargetThinAnnihilator.Single

/-! Coordinate excision and the complementary projection. Repetitions in the list are permitted. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
def excise : List n → Grass n →ₗ[ℂ] Grass n
  | [] => LinearMap.id
  | i :: s => (Paper.subst (Paper.drop i)).toLinearMap.comp (excise s)

def full : List n → Grass n →ₗ[ℂ] Grass n
  | [] => LinearMap.id
  | i :: s => (full s).comp (retain i)

theorem excise_cons (i : n) (s : List n) (W : Grass n) :
    excise (i :: s) W = Paper.subst (Paper.drop i) (excise s W) := rfl

theorem transpose_full (s : List n) (Y W : Grass n) :
    berezinOn (full s Y * W) = berezinOn (Y * excise s W) := by
  induction s generalizing Y with
  | nil => rfl
  | cons i s ih =>
    change berezinOn (full s (retain i Y) * W) = _
    rw [ih, transpose_retain, excise_cons]

theorem drop_twice (i : n) (W : Grass n) :
    Paper.subst (Paper.drop i) (Paper.subst (Paper.drop i) W) =
      Paper.subst (Paper.drop i) W := by
  rw [subst_comp]
  have he : Paper.drop i * Paper.drop i = Paper.drop i := by
    unfold Paper.drop
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    split <;> simp
  rw [he]

theorem drop_exchange (i j : n) (W : Grass n) :
    Paper.subst (Paper.drop i) (Paper.subst (Paper.drop j) W) =
      Paper.subst (Paper.drop j) (Paper.subst (Paper.drop i) W) := by
  rw [subst_comp, subst_comp]
  have he : Paper.drop j * Paper.drop i = Paper.drop i * Paper.drop j := by
    unfold Paper.drop
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext k
    exact mul_comm _ _
  rw [he]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.excise
#print axioms TargetThinAnnihilator.full
#print axioms TargetThinAnnihilator.excise_cons
#print axioms TargetThinAnnihilator.transpose_full
#print axioms TargetThinAnnihilator.drop_twice
#print axioms TargetThinAnnihilator.drop_exchange
