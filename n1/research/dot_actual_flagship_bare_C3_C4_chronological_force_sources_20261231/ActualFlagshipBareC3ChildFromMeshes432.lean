import ActualFlagshipBareJointP3Physical432
import ActualOrdinaryUniversalCoverFromActualMeshes432

/-! Actual ordinary-only chronological C3 bank. Same previous
physical based-curvature key type and exact actual coupled
Laurent lift as the original source; only the incoming bare
A0/ell and full stationary joint field are rebound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open Filter
open scoped BigOperators Matrix Topology
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

abbrev ActualFlagshipC3LiftedBank432 :=
  (Fin 2→Fin 4→ℤ)→(Fin 3→ActualStationaryPlane)→(Fin 3→Fin 3)→ℝ

/-- True output base with the actual bare ordinary history
appended. Center zero; current outgoing constants; full H
average once. No coarse soft penalty in the outgoing base. -/
def actualFlagshipBareOutputBaseCubic432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(B:FirstStationaryPotential M):ℝ:=
  (∑ h:ActualOrdinaryStationaryChannel,
    let U:=actualOrdinarySignedPotential 0 h B
    let F1:=actualOrdinaryStationaryF1 U
    let F2:=actualOrdinaryStationaryF2 U
    let R:=actualOrdinaryOutputRowView432 row
    let E1:=actualFlagshipBareEll0432 (gaugeHs++[step]) R F1
    let E2:=fun p=>actualFlagshipBareEll0432 (gaugeHs++[step]) R F2 p+
      actualFlagshipBareEll1432 (gaugeHs++[step]) R U F1 p
    ∑ p:Paper.Lattice M×HistTwo×Fin 3,
      row.cdout*F1 p*F2 p+E1 p*E2 p)/
    (Fintype.card ActualOrdinaryStationaryChannel:ℝ)

def actualFlagshipBareNextCubicResidual432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(old3:ActualFlagshipC3LiftedBank432)
    (B:FirstStationaryPotential M):ℝ:=
  actualFlagshipBareJointP3_432 gaugeHs step row data cutF
    (actualClassicalC3NextPrior432 (M:=N) old3)
    (Sum.elim (actualFlagshipBareA0432 gaugeHs step B) (fun _=>0)) B-
    actualFlagshipBareOutputBaseCubic432 gaugeHs step row B

def actualFlagshipBareNextCubicPolarized432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(old3:ActualFlagshipC3LiftedBank432)
    (B₁ B₂ B₃:FirstStationaryPotential M):ℝ:=
  let R:=actualFlagshipBareNextCubicResidual432 gaugeHs step row data cutF old3
  (R (B₁+B₂+B₃)-R (B₁+B₂)-R (B₁+B₃)-R (B₂+B₃)+R B₁+R B₂+R B₃)/6

def actualFlagshipBareC3MeshRead432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualOrdinaryCoverMeshFamily432 step I)
    (old3:ActualFlagshipC3LiftedBank432)
    (z:Fin 2→Fin 4→ℤ)(a:Fin 3→Fin 4)(c:Fin 3→Fin 3)(i:ℕ):ℝ:=
  let z':Fin 2→Paper.Lattice (S.coarse i):=fun j μ=>(z j μ:ZMod (S.coarse i).val)
  actualFlagshipBareNextCubicPolarized432 gaugeHs step row (actualOrdinaryCoverMeshData432 step S i)
    (S.cutF i) old3
    (actualOrdinaryOutputUnit432 ((z' 0,a 0),c 0))
    (actualOrdinaryOutputUnit432 ((z' 1,a 1),c 1))
    (actualOrdinaryOutputUnit432 ((0,a 2),c 2))

/-- Identified with the exact actual pre-period cover after
proving absolute periodization. limUnder is not a substitute
for this convergence and source theorem. -/
def actualFlagshipBareC3RecoveredCover432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualOrdinaryCoverMeshFamily432 step I)
    (old3:ActualFlagshipC3LiftedBank432)
    (z:Fin 2→Fin 4→ℤ)(a:Fin 3→Fin 4)(c:Fin 3→Fin 3):ℝ:=
  limUnder atTop (actualFlagshipBareC3MeshRead432 gaugeHs step row S old3 z a c)

/-- Canonical actual C3 child coefficient, using the exact
coupled Laurent sequence, not a new finite mesh fit. -/
def actualFlagshipBareC3ChildLifted432
    (gaugeHs:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(S:ActualOrdinaryCoverMeshFamily432 step I)
    (old3:ActualFlagshipC3LiftedBank432):ActualFlagshipC3LiftedBank432:=
  actualStationaryC3LiftedCover432
    (actualFlagshipBareC3RecoveredCover432 gaugeHs step row S old3)

end Step17Source.Occupied.Marked
