import ActualAnalyticLaurentLiftContour432
import Mathlib.Tactic

/-! Exact finite algebra for literal histExteriorContract on four
physical axes, not a replacement exterior basis. All 16 subset
patterns and each active prefix 0..4, exact q multiplication and
sorted insertion signs. Source-only before replay. -/
set_option maxHeartbeats 5000000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

private theorem actualHistExteriorSubsetCases432 (J:Finset (Fin 4)):
    J=∅ ∨ J={0} ∨ J={1} ∨ J={2} ∨ J={3} ∨
    J={0,1} ∨ J={0,2} ∨ J={0,3} ∨ J={1,2} ∨ J={1,3} ∨ J={2,3} ∨
    J={0,1,2} ∨ J={0,1,3} ∨ J={0,2,3} ∨ J={1,2,3} ∨ J={0,1,2,3}:=by
  revert J
  decide

/-- Exact scalar mask for the stored sorted contraction; keeps the
literal active axes and the original insertion sign. -/
def actualHistExteriorContractCoeff432 (ε:ℤ)(d:ℕ)(p:HistMomentum)
    (J:Finset (Fin 4))(a:Fin 4):ℂ:=
  if a.val<d ∧ a∉J then (-1:ℂ)^((J.filter (fun b=>b<a)).card)*
    (Complex.exp ((ε:ℂ)*Complex.I*p a)-1) else 0

theorem actualHistExteriorContractCoeffRead432 (ε:ℤ)(d:ℕ)
    (u:HistExteriorSymbol)(p:HistMomentum)(J:Finset (Fin 4)):
    histExteriorContract ε d u p J=
      ∑a:Fin 4,actualHistExteriorContractCoeff432 ε d p J a*u p (insert a J):=by
  unfold histExteriorContract
  apply Finset.sum_congr rfl
  intro a _
  by_cases h:a.val<d ∧ a∉J <;> simp [actualHistExteriorContractCoeff432,h]

/-- Inserting an absent physical axis changes the sign count by
exactly one if and only if it precedes the struck axis. -/
theorem actualHistExteriorFilterInsertCount432
    (J:Finset (Fin 4))(a b:Fin 4)(ha:a∉J):
    ((insert a J).filter (fun x=>x<b)).card =
      (J.filter (fun x=>x<b)).card + if a<b then 1 else 0:=by
  classical
  by_cases h:a<b
  · rw [Finset.filter_insert, if_pos h, if_pos h, Finset.card_insert_of_notMem]
    exact fun hmem=>ha (Finset.mem_filter.mp hmem).1
  · simp [Finset.filter_insert,h]

/-- Exact square-zero on the original finite physical exterior
prefix, using an antisymmetric ordered double sum. -/
theorem actualHistExteriorContractSquareZero432 (ε:ℤ)(d:ℕ)(hd:d≤4)
    (u:HistExteriorSymbol)(p:HistMomentum)(J:Finset (Fin 4)):
    histExteriorContract ε d (histExteriorContract ε d u) p J=0:=by
  classical
  let c:=actualHistExteriorContractCoeff432 ε d p
  let P:=fun a b:Fin 4=>c J a*c (insert a J) b*u p (insert b (insert a J))
  have hAnti:∀a b,P a b = -P b a:=by
    intro a b
    by_cases ha:a.val<d ∧ a∉J
    · by_cases hb:b.val<d ∧ b∉J
      · by_cases hab:a=b
        · subst b; simp [P,c,actualHistExteriorContractCoeff432]
        · have hba:b≠a:=Ne.symm hab
          have hbi:b∉insert a J:=by simp [hba,hb.2]
          have hai:a∉insert b J:=by simp [hab,ha.2]
          have hia:a.val<d ∧ a∉insert b J:=⟨ha.1,hai⟩
          have hib:b.val<d ∧ b∉insert a J:=⟨hb.1,hbi⟩
          have hcount1:=actualHistExteriorFilterInsertCount432 J a b ha.2
          have hcount2:=actualHistExteriorFilterInsertCount432 J b a hb.2
          rcases lt_or_gt_of_ne hab with hlt|hgt
          · have hn : ¬ (b < a) :=not_lt_of_ge hlt.le
            simp only [P,c,actualHistExteriorContractCoeff432,if_pos ha,if_pos hb,if_pos hia,if_pos hib,
              hcount1,hcount2,if_pos hlt,if_neg hn,pow_succ,add_zero]
            rw [Finset.insert_comm b a]
            ring
          · have hn : ¬ (a < b) :=not_lt_of_ge hgt.le
            simp only [P,c,actualHistExteriorContractCoeff432,if_pos ha,if_pos hb,if_pos hia,if_pos hib,
              hcount1,hcount2,if_pos hgt,if_neg hn,pow_succ,add_zero]
            rw [Finset.insert_comm b a]
            ring
      · have hbi:¬(b.val<d ∧ b∉insert a J):=fun h=>hb ⟨h.1,fun hm=>h.2 (Finset.mem_insert_of_mem hm)⟩
        simp only [P,c,actualHistExteriorContractCoeff432,if_neg hb,if_neg hbi,mul_zero,zero_mul,neg_zero]
    · have hai:¬(a.val<d ∧ a∉insert b J):=fun h=>ha ⟨h.1,fun hm=>h.2 (Finset.mem_insert_of_mem hm)⟩
      simp only [P,c,actualHistExteriorContractCoeff432,if_neg ha,if_neg hai,mul_zero,zero_mul,neg_zero]
  rw [actualHistExteriorContractCoeffRead432]
  simp_rw [actualHistExteriorContractCoeffRead432,Finset.mul_sum,←mul_assoc]
  change (∑a:Fin 4,∑b:Fin 4,P a b)=0
  have he:(∑a:Fin 4,∑b:Fin 4,P a b)=-(∑a:Fin 4,∑b:Fin 4,P a b):=by
    calc
      _=∑a:Fin 4,∑b:Fin 4,-P b a:=by
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_congr rfl (fun b _=>hAnti a b)
      _=-(∑a:Fin 4,∑b:Fin 4,P b a):=by simp only [Finset.sum_neg_distrib]
      _=_:=by rw [Finset.sum_comm]
  linear_combination he / 2

/-- Distinct exterior argument contractions commute even at the
SAME momentum, because they multiply scalars pointwise and act on
different exterior indices. This does NOT assert lifts commute. -/
theorem actualHistExteriorTensorContractsCommute432 (ε ε':ℤ)
    (u:HistTensorSymbol)(p:HistMomentum)(I J:Finset (Fin 4)):
    histContractTarget ε (histContractSource ε' u) p I J=
      histContractSource ε' (histContractTarget ε u) p I J:=by
  classical
  unfold histContractTarget histContractSource
  simp_rw [actualHistExteriorContractCoeffRead432,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Same-argument tensor contraction squares vanish by the exact
literal physical prefix calculation. -/
theorem actualHistTargetContractSquareZero432 (ε:ℤ)(u:HistTensorSymbol)
    (p:HistMomentum)(I J:Finset (Fin 4)):
    histContractTarget ε (histContractTarget ε u) p I J=0:=
  actualHistExteriorContractSquareZero432 ε 4 (by decide)
    (fun q K=>u q K J) p I

theorem actualHistSourceContractSquareZero432 (ε:ℤ)(u:HistTensorSymbol)
    (p:HistMomentum)(I J:Finset (Fin 4)):
    histContractSource ε (histContractSource ε u) p I J=0:=
  actualHistExteriorContractSquareZero432 ε 4 (by decide)
    (fun q K=>u q I K) p J

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorContractSquareZero432
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorTensorContractsCommute432
