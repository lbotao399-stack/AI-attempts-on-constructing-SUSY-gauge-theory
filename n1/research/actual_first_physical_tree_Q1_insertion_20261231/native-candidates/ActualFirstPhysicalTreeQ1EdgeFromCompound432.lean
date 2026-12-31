import ActualFirstTreeRootCaseFromCompound432

/-! Literal first physical local edge bound, with crossing chosen
by actual hard parity then native centered MID flag and root case
from the genuine chosen forest's exact compound parent receipt.
No independently chosen crossing or common rectangle. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)
  (tree:ActualStationaryPaperTree (N*2))

/-- Actual root case, exact physical read-set inner radius, and
one common outer physical curl cap imply the native-implementable
per-edge ingredient of the full ideal tree gap. True geometry
ensures fixed radii before weak delay; actual K1/rootedBond receipt
is exactly original finite minimizing-frame derivative identity. -/
theorem actualFirstPhysicalTreeQ1EdgeFromCompound432
    (cutHard:Paper.Lattice (N*2))
    (hK:ActualFirstReferenceK1RootedReceipt432 step hNM cutN cutOut Ucopy T)
    (hRoots:ActualFirstHardTreeParentReceipt432 (M:=M) step.L cutN tree)
    (A:FirstStationaryPotential (N*2))(e:FineLink N)(c:Fin 3)
    (hTree:∀l∈actualOrdinaryStationaryTreeLinks tree,A (l,c)=0)
    (R S:ℕ)
    (hR:actualFirstCommonTreeQ1PrefixCap432 step hNM cutN cutOut Ucopy T tree e
      (actualFirstCrossingBond432 N M step.L cutN e)+1≤R)
    (hside:2*R<(N*2).val)(hS:12*R+3≤S)
    (D:ℝ)(hD:0≤D)
    (hCurl:∀x:Paper.Lattice (N*2),
      (∃u:ActualPhysicalCoverRectLift432 S,actualPhysicalCoverPoint432 (tree.root e.1) u.val=x)→
      ∀p:HistTwo,∀a:Fin 3,|actualOrdinaryStationaryF1 A (x,p,a)|≤D):
    |A (e,c)|≤
      (match actualFirstCrossingBond432 N M step.L cutN e with
       | none=>0
       | some q=>|actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
          actualFirstStationaryReferenceChannel432 A (q,c)|)+
      actualFirstTreeQ1LocalCost432 step hNM cutN cutOut Ucopy T tree e
        (actualFirstCrossingBond432 N M step.L cutN e)*((S:ℝ)^2*D):=
  actualFirstPhysicalTreeQ1LocalEdgeBound432 step hNM cutN cutOut Ucopy T tree cutHard hK A e
    (actualFirstCrossingBond432 N M step.L cutN e) c hTree
    (actualFirstTreeRootCaseOfCompound432 step hNM cutN tree hRoots e)
    R S hR hside hS D hD hCurl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstPhysicalTreeQ1EdgeFromCompound432
