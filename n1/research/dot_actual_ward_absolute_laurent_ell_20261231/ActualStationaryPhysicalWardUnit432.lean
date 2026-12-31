import ActualOrdinaryClassicalChildRecord432
import Mathlib.LinearAlgebra.Multilinear.Basic

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
variable {M:ℕ+}

/-- Actual physical coarse gauge parameter in the same real
color coordinate as the stationary output. No AP on gauge. -/
abbrev ActualStationaryGaugeParameter432 (M:ℕ+) := Paper.Lattice M×Fin 3→ℝ

def actualStationaryGaugeUnit432 (x:Paper.Lattice M)(c:Fin 3):
    ActualStationaryGaugeParameter432 M:=
  fun e=>if e=(x,c) then 1 else 0

/-- Literal derivative of g_x V_e g_(x+ei)^-1 at trivial field. -/
def actualStationaryOutputGradient432 (u:ActualStationaryGaugeParameter432 M):
    FirstStationaryPotential M:=
  fun e=>u (e.1.1,e.2)-u (e.1.1+Paper.unitStep e.1.2,e.2)

/-- Exact stored positive link decomposition of a localized
actual coarse gauge parameter. Incoming contribution uses the
physical predecessor (not a differently oriented stored link). -/
theorem actualStationaryGaugeUnitGradient432 (x:Paper.Lattice M)(c:Fin 3):
    actualStationaryOutputGradient432 (actualStationaryGaugeUnit432 x c)=
      ∑ i:Fin 4,
        (actualOrdinaryOutputUnit432 ((x,i),c)-
          actualOrdinaryOutputUnit432 ((x-Paper.unitStep i,i),c)):=by
  classical
  funext e
  simp only [Finset.sum_apply,Pi.sub_apply]
  rw [Finset.sum_eq_single e.1.2]
  · simp [actualStationaryOutputGradient432,actualStationaryGaugeUnit432,
      actualOrdinaryOutputUnit432,Prod.mk.injEq,eq_sub_iff_add_eq]
  · intro i _ hi
    simp [actualOrdinaryOutputUnit432,Prod.mk.injEq,hi,Ne.symm hi]
  · simp

/-- The exact finite physical Ward sum on ACTUAL output units.
Here P is the actual stationary polarized Taylor coefficient;
its slot Ward annihilation still must be supplied by the true
full stationary gauge covariance and lower-order matching.
This algebra leaf does not manufacture that premise. -/
theorem actualStationaryPhysicalWardUnitSyzygy432 (k:ℕ)
    (P:MultilinearMap ℝ (fun _ : Fin k=>FirstStationaryPotential M) ℝ)
    (j:Fin k)(b:Fin k→FirstStationaryPotential M)
    (x:Paper.Lattice M)(c:Fin 3)
    (hWard:P (Function.update b j
      (actualStationaryOutputGradient432 (actualStationaryGaugeUnit432 x c)))=0):
    (∑ i:Fin 4,
      (P (Function.update b j (actualOrdinaryOutputUnit432 ((x,i),c)))-
        P (Function.update b j
          (actualOrdinaryOutputUnit432 ((x-Paper.unitStep i,i),c)))))=0:=by
  rw [actualStationaryGaugeUnitGradient432,
    P.map_update_sum] at hWard
  simpa only [P.map_update_sub] using hWard

/-- The root-fixed final occurrence, shifted to its physical
predecessor, reanchors the other genuine relative positions
by +ei simultaneously. No independent momentum substitution
or finite shortest displacement. -/
theorem actualStationaryAnchorLastPredecessor432 (k:ℕ)
    (z:Fin k→Paper.Lattice M)(i:Fin 4):
    (fun j:Fin (k+1)=>
      Fin.lastCases (-Paper.unitStep i) z j+Paper.unitStep i)=
      Fin.lastCases 0 (fun j=>z j+Paper.unitStep i):=by
  funext j
  refine Fin.lastCases ?_ (fun a=> ?_) j
  · simp
  · simp

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStationaryGaugeUnitGradient432
#print axioms Step17Source.Occupied.Marked.actualStationaryPhysicalWardUnitSyzygy432
#print axioms Step17Source.Occupied.Marked.actualStationaryAnchorLastPredecessor432
