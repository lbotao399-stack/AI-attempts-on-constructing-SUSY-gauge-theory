import ActualPortHeatPairProjectionOrthogonalCore432
import YM.CF.Fock.Grade
/-! Actual native rank cap for the same pair projection list. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 950000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortHeatPairsProjectionCap432(J:Op n)(l:List (ActualPortHeatPair432 n))
    (hEach:∀p∈l,IsStarProjection (actualPortHeatPairP432 p) ∧
      trace (actualPortHeatPairP432 p)=2 ∧ actualPortHeatPairP432 p*J=J*cc (actualPortHeatPairP432 p))
    (hCross:l.Pairwise fun p q=>actualPortHeatPairP432 p*actualPortHeatPairP432 q=0):
    2*l.length≤Fintype.card n:=by
  obtain ⟨hP,htr,hPJ⟩:=actualPortHeatPairsProjectionFacts432 J l hEach hCross
  obtain ⟨U,s,hs⟩:=spot_projection (actualPortHeatPairsProjection432 l) hP
  rw [hs,trace_twist,trace_cut] at htr
  have hh:s.card=2*l.length:=by exact_mod_cast htr
  rw [←hh]
  exact Finset.card_le_univ s

end
end Paper
#print axioms Paper.actualPortHeatPairsProjectionCap432
