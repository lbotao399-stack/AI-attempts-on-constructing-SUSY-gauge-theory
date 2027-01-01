import ActualOldOrdinaryCellFineBandAlias432
/-! The actual alias-diagonal fine band inherits idempotent and
Hermitian properties entrywise from same variable spin P_l;
literal spin and alias roster, no extra fitted projection. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasBandProjectionLaws432(L:ℕ)(P:HistAlias L→Matrix (Fin 4) (Fin 4) ℂ)
    (hP:∀l,P l*P l=P l)(hH:∀l,(P l)ᴴ=P l):
    let D:=actualOldOrdinaryCellAliasBandDiagonal432 L P
    D*D=D ∧ Dᴴ=D:=by
  dsimp
  constructor
  · ext a b
    simp only [Matrix.mul_apply,actualOldOrdinaryCellAliasBandDiagonal432,Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a.1]
    · simp only [if_true]
      by_cases h:a.1=b.1
      · simp_rw [if_pos h]
        have he:=congrFun (congrFun (hP a.1) a.2) b.2
        exact he
      · simp [h]
    · intro l _ hl;simp [Ne.symm hl]
    · simp
  · ext a b
    simp only [Matrix.conjTranspose_apply,actualOldOrdinaryCellAliasBandDiagonal432]
    by_cases h:a.1=b.1
    · rw [if_pos h,if_pos h.symm]
      rw [←h]
      exact congrFun (congrFun (hH a.1) a.2) b.2
    · simp [h,Ne.symm h]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasBandProjectionLaws432
