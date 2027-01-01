import ActualAnalyticLaurentLiftContour432
import Mathlib.Tactic

/-! Exact finite algebra for literal histExteriorContract on four
physical axes, not a replacement exterior basis. All 16 subset
patterns and each active prefix 0..4, exact q multiplication and
sorted insertion signs. Source-only before replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

private theorem actualHistExteriorSubsetCases432 (J:Finset (Fin 4)):
    J=∅ ∨ J={0} ∨ J={1} ∨ J={2} ∨ J={3} ∨
    J={0,1} ∨ J={0,2} ∨ J={0,3} ∨ J={1,2} ∨ J={1,3} ∨ J={2,3} ∨
    J={0,1,2} ∨ J={0,1,3} ∨ J={0,2,3} ∨ J={1,2,3} ∨ J={0,1,2,3}:=by
  revert J
  decide

/-- Exact square-zero of every genuine active-axis prefix. -/
theorem actualHistExteriorContractSquareZero432 (ε:ℤ)(d:ℕ)(hd:d≤4)
    (u:HistExteriorSymbol)(p:HistMomentum)(J:Finset (Fin 4)):
    histExteriorContract ε d (histExteriorContract ε d u) p J=0:=by
  have hc:d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4:=by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;>
    rcases actualHistExteriorSubsetCases432 J with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [histExteriorContract,Fin.sum_univ_succ,Finset.filter_insert] <;> ring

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
