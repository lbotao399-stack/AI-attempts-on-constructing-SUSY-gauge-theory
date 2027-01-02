import ActualNativeBareProjectionFieldBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000
variable {I Read X:Type}[DecidableEq I][NormedAddCommGroup X][NormedSpace ℝ X]

theorem actualNativePathIfWeight432(p:Prop)[dp:Decidable p](A B:ActualCountableColorPath I I Read)
    (hA:∀i j p,1≤A.weight i j p)(hB:∀i j p,1≤B.weight i j p):
    ∀i j q,1≤(if p then A else B).weight i j q:=by
  cases dp with
  | isTrue h=>exact hA
  | isFalse h=>exact hB

theorem actualNativeBareGroupedTermWeight432(D T:ActualCountableColorPath I I Read)
    (hD:∀i j p,1≤D.weight i j p)(hT:∀i j p,1≤T.weight i j p)(k j r:ℕ):
    ∀i t p,1≤(actualNativeBareGroupedTerm432 D T k j r).weight i t p:=by
  apply actualNativePathIfWeight432
  · intro i t p
    exact one_le_mul_of_one_le_of_one_le (actualNativePathWeightPowOne432 D hD j i p.1 p.2.1)
      (actualNativePathWeightPowOne432 T hT r p.1 t p.2.2)
  · intro i t p; exact p.elim

theorem actualNativeBareGroupedSignWeight432(D T:ActualCountableColorPath I I Read)
    (hD:∀i j p,1≤D.weight i j p)(hT:∀i j p,1≤T.weight i j p)(k:ℕ):
    ∀i j p,1≤(actualNativeBareGroupedSign432 D T k).weight i j p:=by
  intro i j p
  exact actualNativeBareGroupedTermWeight432 D T hD hT k p.1 p.2.1 i j p.2.2

theorem actualNativeBareProjectionWeight432(H D T:ActualCountableColorPath I I Read)
    (hH:∀i j p,1≤H.weight i j p)(hD:∀i j p,1≤D.weight i j p)(hT:∀i j p,1≤T.weight i j p)(k:ℕ):
    ∀i j p,1≤(actualNativeBareProjectionPath432 H D T k).weight i j p:=by
  intro i j p
  cases p with
  | inl p=>change (1:ℝ)≤1;exact le_rfl
  | inr p=>exact one_le_mul_of_one_le_of_one_le (hH i p.1 p.2.1) (actualNativeBareGroupedSignWeight432 D T hD hT k p.1 j p.2.2)

theorem actualNativePathJetRecurrenceFinite432(q0 q1 q2:ℝ≥0∞)(h0:q0≠⊤)(h1:q1≠⊤)(h2:q2≠⊤):
    ∀r:ℕ,(actualNativePathJetRecurrence432 q0 q1 q2 r).1≠⊤ ∧
      (actualNativePathJetRecurrence432 q0 q1 q2 r).2.1≠⊤ ∧ (actualNativePathJetRecurrence432 q0 q1 q2 r).2.2≠⊤:=by
  intro r
  induction r with
  | zero=>norm_num [actualNativePathJetRecurrence432]
  | succ r ih=>
    obtain ⟨ha,hb,hc⟩:=ih
    dsimp only [actualNativePathJetRecurrence432]
    refine ⟨?_,?_,?_⟩ <;> finiteness

theorem actualNativeBareProjectionBudgetValuesFinite432(h0 h1 h2 d1 d2 t0 t1 t2:ℝ≥0∞)(k:ℕ)
    (hh0:h0≠⊤)(hh1:h1≠⊤)(hh2:h2≠⊤)(hd1:d1≠⊤)(hd2:d2≠⊤)(ht0:t0≠⊤)(ht1:t1≠⊤)(ht2:t2≠⊤):
    let V:=actualNativeBareProjectionJetBudgetValues432 h0 h1 h2 d1 d2 t0 t1 t2 k
    V.1≠⊤∧V.2.1≠⊤∧V.2.2≠⊤:=by
  let B:=actualNativeBareRemainderJetBudget432 d1 d2 t0 t1 t2
  have hB(r:ℕ):(B r).1≠⊤∧(B r).2.1≠⊤∧(B r).2.2≠⊤:=by
    obtain ⟨ha,hb,hc⟩:=actualNativePathJetRecurrenceFinite432 t0 t1 t2 ht0 ht1 ht2 r
    dsimp [B,actualNativeBareRemainderJetBudget432]
    refine ⟨?_,?_,?_⟩ <;> finiteness
  have hB0:(∑r∈Finset.range k,(B r).1)≠⊤:=ENNReal.sum_ne_top.mpr (fun r _=>(hB r).1)
  have hB1:(∑r∈Finset.range k,(B r).2.1)≠⊤:=ENNReal.sum_ne_top.mpr (fun r _=>(hB r).2.1)
  have hB2:(∑r∈Finset.range k,(B r).2.2)≠⊤:=ENNReal.sum_ne_top.mpr (fun r _=>(hB r).2.2)
  change (ENNReal.ofReal ‖(1/2:ℂ)‖ *(1+ENNReal.ofReal ‖(1/16:ℂ)‖ *(h0*(2*∑r∈Finset.range k,(B r).1))))≠⊤ ∧
      (ENNReal.ofReal ‖(1/2:ℂ)‖ *(0+ENNReal.ofReal ‖(1/16:ℂ)‖ *(h1*(2*∑r∈Finset.range k,(B r).1)+h0*(2*∑r∈Finset.range k,(B r).2.1))))≠⊤ ∧
      (ENNReal.ofReal ‖(1/2:ℂ)‖ *(0+ENNReal.ofReal ‖(1/16:ℂ)‖ *(h2*(2*∑r∈Finset.range k,(B r).1)+2*(h1*(2*∑r∈Finset.range k,(B r).2.1))+h0*(2*∑r∈Finset.range k,(B r).2.2))))≠⊤
  refine ⟨?_,?_,?_⟩ <;> finiteness
#print axioms actualNativeBareProjectionWeight432
#print axioms actualNativePathJetRecurrenceFinite432
#print axioms actualNativeBareProjectionBudgetValuesFinite432
end
end Step17Source.Occupied.Marked
