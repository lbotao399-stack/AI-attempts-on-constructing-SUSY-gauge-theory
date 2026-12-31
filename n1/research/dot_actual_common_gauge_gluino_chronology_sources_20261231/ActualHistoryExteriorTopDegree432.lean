import ActualHistoryExteriorContractAlgebra432
import ActualHistoryAnalyticDivQMul432

/-! Actual top-degree exterior contraction on the literal full four
physical axes. At a genuine puncture, closure of top component
forces zero; harmonic extension uses actual analytic continuity.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualHistExteriorTopSingle432 (ε:ℤ)(u:HistExteriorSymbol)
    (p:HistMomentum)(a:Fin 4):
    histExteriorContract ε 4 u p (Finset.univ.erase a)=
      (-1:ℂ)^(((Finset.univ.erase a).filter (fun b=>b<a)).card)*
        histExteriorCoordinate432 ε a p*u p Finset.univ:=by
  unfold histExteriorContract
  rw [Finset.sum_eq_single a]
  · have hlt:a.val<4:=a.isLt
    simp [hlt,Finset.insert_erase (Finset.mem_univ a),histExteriorCoordinate432]
  · intro b hb hba
    have hbmem:b∈(Finset.univ:Finset (Fin 4)).erase a:=
      Finset.mem_erase.mpr ⟨hba,Finset.mem_univ b⟩
    simp [hbmem]
  · simp

/-- Actual closed top-degree coefficient vanishes at any point
with a nonzero actual coordinate q. -/
theorem actualHistExteriorTopClosedZero432 (ε:ℤ)(u:HistExteriorSymbol)
    (p:HistMomentum)(hc:∀J,histExteriorContract ε 4 u p J=0)
    (a:Fin 4)(hq:histExteriorCoordinate432 ε a p≠0):u p Finset.univ=0:=by
  have h:=hc (Finset.univ.erase a)
  rw [actualHistExteriorTopSingle432] at h
  have hn:(-1:ℂ)^(((Finset.univ.erase a).filter (fun b=>b<a)).card)*
      histExteriorCoordinate432 ε a p≠0:=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq
  exact (mul_eq_zero.mp h).resolve_left hn

/-- On a true admitted complex coordinate box, any nonzero physical
momentum has a nonzero q for either actual sign. -/
theorem actualHistExteriorPuncturedQ432 (ε:ℤ)(hε:ε=1 ∨ ε= -1)
    (p:HistMomentum)(hp:∀i,|(p i).re|<2*Real.pi)(hn:p≠0):
    ∃a:Fin 4,histExteriorCoordinate432 ε a p≠0:=by
  by_contra H
  push_neg at H
  apply hn
  funext i
  have hi:=H i
  unfold histExteriorCoordinate432 at hi
  rcases hε with rfl|rfl
  · exact (actualHistQComplexCoordinateZero432 (p i) (hp i)).mp (by simpa using hi)
  · have hp':|(-(p i)).re|<2*Real.pi:=by simpa using hp i
    have hi':Complex.exp (Complex.I*(-p i))-1=0:=by
      simpa only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,mul_neg] using hi
    exact neg_eq_zero.mp ((actualHistQComplexCoordinateZero432 (-(p i)) hp').mp hi')

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistExteriorTopClosedZero432
