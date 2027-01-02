import ActualStationaryLaurentDivisionRoster432
import ActualPhysicalLaurentExteriorLift432
import Mathlib.Tactic

/-! Literal relative exponent length on the original physical numbered
Laurent roster. Actual signed partial coordinate and future-axis
evaluation never increase this length. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

def rawTopNativeLaurentLength432 {k:ℕ}(n:ActualStationaryLaurentExponent432 k):ℕ:=
  ∑q:Fin k×Fin 4,(n q).natAbs

theorem rawTopNativeLaurentPartialAbs432(a:ℤ)(j:Fin a.natAbs):
    (actualStationaryLaurentPartialExp432 a j).natAbs≤a.natAbs:=by
  unfold actualStationaryLaurentPartialExp432
  split
  · omega
  · simp

theorem rawTopNativeLaurentCoordinateLength432 {k:ℕ}(n:ActualStationaryLaurentExponent432 k)(q:Fin k×Fin 4):
    (n q).natAbs≤rawTopNativeLaurentLength432 n:=by
  unfold rawTopNativeLaurentLength432
  exact Finset.single_le_sum (f:=fun r:Fin k×Fin 4=>(n r).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ q)

theorem rawTopNativeLaurentDivisionLength432 {k:ℕ}(q:Fin k×Fin 4)(p:ActualStationaryLaurentDivisionKey432 k q):
    rawTopNativeLaurentLength432 (actualStationaryLaurentDivExponent432 q p)≤rawTopNativeLaurentLength432 p.1:=by
  apply Finset.sum_le_sum
  intro r _
  by_cases h:r=q
  · subst r
    rw [actualStationaryLaurentDivRead432]
    exact rawTopNativeLaurentPartialAbs432 _ _
  · rw [actualStationaryLaurentDivOther432 _ _ h]

theorem rawTopNativeLaurentLiftLength432 {k:ℕ}(g:Fin k)(p:ActualPhysicalLaurentLiftKey432 k g):
    rawTopNativeLaurentLength432 (actualPhysicalLaurentLiftExponent432 g p)≤
      rawTopNativeLaurentLength432 p.2.2.1:=by
  refine (show rawTopNativeLaurentLength432 (actualPhysicalLaurentLiftExponent432 g p)≤
      rawTopNativeLaurentLength432 (actualStationaryLaurentDivExponent432 (g,p.1) p.2.2) from ?_).trans
    (rawTopNativeLaurentDivisionLength432 (g,p.1) p.2.2)
  apply Finset.sum_le_sum
  intro r _
  unfold actualPhysicalLaurentLiftExponent432
  split <;>simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLaurentPartialAbs432
#print axioms Step17Source.Occupied.Marked.rawTopNativeLaurentDivisionLength432
#print axioms Step17Source.Occupied.Marked.rawTopNativeLaurentLiftLength432
