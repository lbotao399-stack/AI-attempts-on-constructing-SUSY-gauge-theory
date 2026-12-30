import OriginalActualRepairColorSeparated851
import Mathlib.Tactic

/-! Exact JOINT marginal of the original normalized finite cut tree.
Unlike the product test theorem, the result identifies the entire
tuple law and hence permits arbitrary tests of an interleaved
collection of separated retained runs. -/
namespace XuGap.ActualRepairColorWord851
open scoped BigOperators
noncomputable section

inductive GapTree : ℕ→Type
 | leaf (n:ℕ):GapTree n
 | join (m n:ℕ)(left:GapTree m)(right:GapTree n):GapTree (m+(n+1))

@[reducible] def LeafWords : {n:ℕ}→GapTree n→Type
 | _,.leaf n=>Words n
 | _,.join _ _ a b=>LeafWords a×LeafWords b

instance {n:ℕ}(t:GapTree n):Fintype (LeafWords t):=by
  induction t with
  | leaf=>unfold LeafWords;infer_instance
  | join _ _ a b ha hb=>unfold LeafWords;infer_instance

def leafRead : {n:ℕ}→(t:GapTree n)→Words n→LeafWords t
 | _,.leaf _=>id
 | _,.join m n a b=>fun w=>
    let p:=(gapWordEquiv m n).symm w
    (leafRead a p.1,leafRead b p.2.2)

def leafLaw : {n:ℕ}→(t:GapTree n)→LeafWords t→ℝ
 | _,.leaf n=>openLaw n
 | _,.join _ _ a b=>fun u=>leafLaw a u.1*leafLaw b u.2

def leafIndicator {n:ℕ}(t:GapTree n)(u:LeafWords t)(w:Words n):ℝ:=by
  classical exact if leafRead t w=u then 1 else 0

theorem actualLeafMass {n:ℕ}(t:GapTree n):∑ u:LeafWords t,leafLaw t u=1:=by
  induction t with
  | leaf n=>exact openLawMass n
  | join m n a b ha hb=>
    change (∑u:LeafWords a×LeafWords b,leafLaw a u.1*leafLaw b u.2)=1
    rw [Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum,hb,mul_one]
    exact ha

theorem leafIndicatorJoin {m n:ℕ}(a:GapTree m)(b:GapTree n)(u:LeafWords a×LeafWords b):
    leafIndicator (.join m n a b) u=splitTest m n (leafIndicator a u.1) (leafIndicator b u.2):=by
  classical
  rcases u with ⟨u1,u2⟩
  funext w
  simp only [leafIndicator,splitTest,leafRead]
  by_cases ha:leafRead a ((gapWordEquiv m n).symm w).1=u1 <;> by_cases hb:leafRead b ((gapWordEquiv m n).symm w).2.2=u2 <;> simp [ha,hb]

theorem actualJointLeafMarginal {n:ℕ}(t:GapTree n)(u:LeafWords t):
    openExpectation n (leafIndicator t u)=leafLaw t u:=by
  classical
  induction t with
  | leaf n=>
    change Words n at u
    unfold openExpectation leafIndicator leafLaw leafRead
    simp only [id_eq, mul_ite, mul_one,mul_zero]
    rw [Finset.sum_ite_eq'];simp
  | join m n a b ha hb=>
    rw [leafIndicatorJoin,actualGapExpectation,ha,hb]
    rfl

theorem actualArbitraryLeafTest {n:ℕ}(t:GapTree n)(F:LeafWords t→ℝ):
    openExpectation n (fun w=>F (leafRead t w))=∑u:LeafWords t,leafLaw t u*F u:=by
  classical
  unfold openExpectation
  calc
    _=∑ w:Words n,∑ u:LeafWords t,openLaw n w*leafIndicator t u w*F u:=by
      apply Finset.sum_congr rfl;intro w _
      unfold leafIndicator
      simp
    _=∑ u:LeafWords t,openExpectation n (leafIndicator t u)*F u:=by
      unfold openExpectation
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _=_:=by simp_rw [actualJointLeafMarginal]

theorem actualArbitraryCyclicLeafTest {n:ℕ}(hn:0<n)(t:GapTree n)(F:LeafWords t→ℝ):
    (∑w:Words (n+1),cycLaw (n+1) w*F (leafRead t (Fin.tail w)))=
      ∑u:LeafWords t,leafLaw t u*F u:=by
  rw [actualCyclicCutExpectation n hn (fun x=>F (leafRead t x)),actualArbitraryLeafTest]

end
end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.actualLeafMass
#print axioms XuGap.ActualRepairColorWord851.actualJointLeafMarginal
#print axioms XuGap.ActualRepairColorWord851.actualArbitraryLeafTest
#print axioms XuGap.ActualRepairColorWord851.actualArbitraryCyclicLeafTest
