import ChargeLimit.WordShifts
import ChargeLimit.StepCriterion

/-! The steps descend through the Gram radical. Equations and
norm tests are transferred from finite words by density. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}

namespace ShiftLaw
variable (h : ShiftLaw G S) (C : Carrier G)

include h in
theorem extension (ht : 0 < t) (a : Three) :
    ∃ A : EndOp C.H, ∀ x, A (C.eval x) = C.eval (S t a x) := by
  refine C.words.extend (h.linear C ht a) (C:=1) ?_
  intro x
  rw [one_mul]
  exact h.contract C ht a x

def step (h : ShiftLaw G S) (C : Carrier G) (t : ℝ) (a : Three) : EndOp C.H :=
  if ht : 0 < t then (h.extension C ht a).choose else 0

theorem action (ht : 0 < t) (a : Three) (x : D) :
    h.step C t a (C.eval x) = C.eval (S t a x) := by
  rw [step,dif_pos ht]
  exact (h.extension C ht a).choose_spec x

theorem compose (hs : 0 < s) (ht : 0 < t) (a b : Three) :
    h.step C (s+t) (a+b) = h.step C s a * h.step C t b := by
  apply C.words.determine
  intro x y
  change ⟪C.eval x,h.step C (s+t) (a+b) (C.eval y)⟫_ℂ =
    ⟪C.eval x,h.step C s a (h.step C t b (C.eval y))⟫_ℂ
  rw [h.action _ (add_pos hs ht),h.action _ ht,h.action _ hs,C.form,C.form,h.sum s t hs ht]

theorem adjoint (ht : 0 < t) (a : Three) : star (h.step C t a) = h.step C t (-a) := by
  apply C.words.determine
  intro x y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    h.action _ ht,h.action _ ht,C.form,C.form,h.reflect _ ht,neg_neg]

theorem norm_le (ht : 0 < t) (a : Three) : ‖h.step C t a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  refine C.words.total.induction_on (p:=fun v => ‖h.step C t a v‖ ≤ ‖v‖)
    v (isClosed_le (h.step C t a).continuous.norm continuous_norm) ?_
  intro x
  rw [h.action C ht]
  exact h.contract C ht a x

theorem test_iff : Difference (h.step C) ↔ StepTest G S := by
  constructor
  · intro hd t ht a ha x
    have he := hd t ht a ha (C.eval x)
    rwa [h.action _ ht,h.action _ ht,← map_sub,← map_sub,C.length,C.length] at he
  intro hd t ht a ha v
  refine C.words.total.induction_on
    (p:=fun v => ‖h.step C t a v - h.step C t 0 v‖ ≤ ‖v - h.step C t 0 v‖)
    v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [h.action _ ht,h.action _ ht,← map_sub,← map_sub,C.length,C.length]
  exact hd t ht a ha x

end ShiftLaw
end ChargeLimit.Heat
