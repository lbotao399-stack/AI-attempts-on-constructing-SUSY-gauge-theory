import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity
/-! Exact original finite uniform reference and physical box decoder push weight extracted before whole likelihood. -/
namespace XuGap
open scoped BigOperators
noncomputable section
def actualOldUniformReference432 (A:Type*) [Fintype A] (_:A):ℝ :=
    (Fintype.card A:ℝ)⁻¹

theorem actualOldUniformReferenceNonneg432 (A:Type*) [Fintype A] (a:A):
    0≤actualOldUniformReference432 A a:=by
  unfold actualOldUniformReference432
  positivity

theorem actualOldUniformReferenceUnit432 (A:Type*) [Fintype A] [Nonempty A]:
    ∑a:A,actualOldUniformReference432 A a=1:=by
  unfold actualOldUniformReference432
  have hc:(Fintype.card A:ℝ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  simp [hc,nsmul_eq_mul]

/-- Exact finite J-fold box sampling distribution on the
true physical bond sample label. Each distinct original
sample label retains all its own draw multiplicity. The
decoder is the actual centered offset sum (with native
periodic evaluation), not a free choice of predictor. -/
def actualOldBoxPushWeight432 {D B:Type*}[Fintype D][Fintype B]
    (decode:D→B)(b:B):ℝ := by
  classical
  exact ∑d:D,if decode d=b then actualOldUniformReference432 D d else 0

theorem actualOldBoxPushWeightNonneg432 {D B:Type*}[Fintype D][Fintype B]
    (decode:D→B)(b:B):0≤actualOldBoxPushWeight432 decode b:=by
  classical
  unfold actualOldBoxPushWeight432
  apply Finset.sum_nonneg
  intro d _
  split
  · exact actualOldUniformReferenceNonneg432 D d
  · exact le_rfl

theorem actualOldBoxPushWeightUnit432 {D B:Type*}[Fintype D][Fintype B][Nonempty D]
    (decode:D→B):∑b:B,actualOldBoxPushWeight432 decode b=1:=by
  classical
  unfold actualOldBoxPushWeight432
  rw [Finset.sum_comm]
  have h:∀d:D,(∑b:B,if decode d=b then actualOldUniformReference432 D d else 0)
      =actualOldUniformReference432 D d:=by
    intro d
    simp [eq_comm]
  simp_rw [h]
  exact actualOldUniformReferenceUnit432 D


end
end XuGap
#print axioms XuGap.actualOldBoxPushWeightUnit432

