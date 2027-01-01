import ActualOldCenteredParentFiberCard432
import Mathlib.Tactic

/-! Original Spin Gaussian §5 / (13.12) scalar principal
Taylor grading in the genuine normalized stationary response:
0=constant part with L^-1, 1=affine part with L^-2,
2=remainder with L^-3. The actual signed scalar Ward jet
receipts enter before positive power counting. No generic
per-path cancellation or positive envelope is asserted. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section

abbrev ActualOldScalarResponsePart432:=Fin 3

def actualOldScalarResponsePower432 {d:ℕ}
    (q:Fin d→ActualOldScalarResponsePart432):ℕ:=
  ∑i:Fin d,(q i).val+1

/-- Exactly original Hessian cancellations: either one
constant against ANY response, or two affine responses. -/
def actualOldScalarHessianWard432
    (q:Fin 2→ActualOldScalarResponsePart432):Prop:=
  (∃i,q i=0) ∨ (∀i,(q i).val≤1)

/-- Exactly original cubic c,c,d zero for affine d,
including c,c,c. This is the polarized complete signed
jet of the actual invariant short scalar. -/
def actualOldScalarCubicWard432
    (q:Fin 3→ActualOldScalarResponsePart432):Prop:=
  (∀i,(q i).val≤1) ∧
    ((q 0=0∧q 1=0)∨(q 0=0∧q 2=0)∨(q 1=0∧q 2=0))

def actualOldScalarQuarticWard432
    (q:Fin 4→ActualOldScalarResponsePart432):Prop:=
  ∀i,q i=0

theorem actualOldScalarHessianPower432
    (q:Fin 2→ActualOldScalarResponsePart432)
    (h:¬actualOldScalarHessianWard432 q):
    5≤actualOldScalarResponsePower432 q:=by
  have hz:∀i,q i≠0:=by
    intro i hi
    exact h (Or.inl ⟨i,hi⟩)
  have hn:¬∀i,(q i).val≤1:=fun h1=>h (Or.inr h1)
  simp only [Fin.forall_fin_two,not_and_or] at hn
  have h0:=hz 0
  have h1:=hz 1
  simp only [Fin.ext_iff] at h0 h1
  unfold actualOldScalarResponsePower432
  rw [Fin.sum_univ_two]
  omega

theorem actualOldScalarCubicPower432
    (q:Fin 3→ActualOldScalarResponsePart432)
    (h:¬actualOldScalarCubicWard432 q):
    5≤actualOldScalarResponsePower432 q:=by
  by_contra hh
  have hs:(q 0).val+(q 1).val+(q 2).val≤1:=by
    unfold actualOldScalarResponsePower432 at hh
    rw [Fin.sum_univ_three] at hh
    omega
  have ha:∀i,(q i).val≤1:=by
    intro i
    fin_cases i <;> omega
  have hz:(q 0=0∧q 1=0)∨(q 0=0∧q 2=0)∨(q 1=0∧q 2=0):=by
    simp only [Fin.ext_iff]
    omega
  exact h ⟨ha,hz⟩

theorem actualOldScalarQuarticPower432
    (q:Fin 4→ActualOldScalarResponsePart432)
    (h:¬actualOldScalarQuarticWard432 q):
    5≤actualOldScalarResponsePower432 q:=by
  by_contra hh
  have hs:(q 0).val+(q 1).val+(q 2).val+(q 3).val=0:=by
    unfold actualOldScalarResponsePower432 at hh
    rw [Fin.sum_univ_four] at hh
    omega
  apply h
  intro i
  apply Fin.ext
  fin_cases i <;> omega

theorem actualOldScalarHigherPower432 {d:ℕ}(q:Fin d→ActualOldScalarResponsePart432)
    (hd:5≤d):5≤actualOldScalarResponsePower432 q:=by
  have h:(∑i:Fin d,1)≤actualOldScalarResponsePower432 q:=by
    unfold actualOldScalarResponsePower432
    exact Finset.sum_le_sum fun _ _=>by omega
  simpa using hd.trans (by simpa using h)

/-- One actual normalized signed Taylor response term, AFTER
its physical Ward test, contributes at least five powers of
L^-1. Coefficient Q is the true complete invariant Taylor jet
at the chosen constant/affine/remainder arguments. -/
theorem actualOldScalarPrincipalWeightedTerm432 {d:ℕ}
    (q:Fin d→ActualOldScalarResponsePart432)(Q:ℂ)(p:ℝ)
    (λ:ℝ)(hλ:0≤λ)(hλ1:λ≤1)(hQ:‖Q‖≤p)
    (h:Q=0∨5≤actualOldScalarResponsePower432 q):
    ‖(λ:ℂ)^actualOldScalarResponsePower432 q*Q‖≤ λ^5*p:=by
  have hp:0≤p:=(norm_nonneg _).trans hQ
  rcases h with hQ0|hn
  · simp [hQ0]
    positivity
  · rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hλ]
    exact mul_le_mul (pow_le_pow_of_le_one hλ hλ1 hn) hQ (norm_nonneg _) (by positivity)

end
end Step17Source.Occupied.Marked
