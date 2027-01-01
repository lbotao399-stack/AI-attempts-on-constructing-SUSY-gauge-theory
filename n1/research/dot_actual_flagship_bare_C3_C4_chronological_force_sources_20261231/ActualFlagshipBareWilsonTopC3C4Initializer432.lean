import ActualFlagshipBareRectC3C4Chronological432

/-! Exact Wilson initialization of the represented canonical base.
H0=I only gives quadratic matching. The actual selected modified
metric and ell can have nonlinear cubic/quartic mismatch. Construct
the top C3 then C4 residual, including the fresh cubic quartic
subtraction, before chronological ordinary blocking. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Filter
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix Topology
variable {N:ℕ+}

/-- Original §16.1 unweighted Wilson action A_W=1/2 sum r_p²
in physical iPauli normalization. Third sine coefficient formula
is just F1*F2 since chord differs first at fourth order. -/
def actualFlagshipWilsonTopCubic432 (A:FirstStationaryPotential N):ℝ:=
  ∑ p:Paper.Lattice N×HistTwo×Fin 3,
    actualOrdinaryStationaryF1 A p*actualOrdinaryStationaryF2 A p

def actualFlagshipWilsonTopQuartic432 (A:FirstStationaryPotential N):ℝ:=
  let F1:=actualOrdinaryStationaryF1 A
  let F2:=actualOrdinaryStationaryF2 A
  let F3:=actualOrdinaryStationaryF3_432 A
  (∑ p:Paper.Lattice N×HistTwo×Fin 3,
    F1 p*F3 p+(1/2:ℝ)*(F2 p)^2)+
  (1/8:ℝ)*∑ p:Paper.Lattice N×HistTwo,
    (∑ c:Fin 3,F1 (p.1,p.2,c)^2)^2

/-- Actual represented bare canonical base at the top chosen
row, with bare history [], center0, no soft bond. -/
def actualFlagshipRepresentedTopCubic432
    (row:ActualOrdinaryRowConstants)(A:FirstStationaryPotential N):ℝ:=
  (∑ h:ActualOrdinaryStationaryChannel,
    let U:=actualOrdinarySignedPotential 0 h A
    let F1:=actualOrdinaryStationaryF1 U
    let F2:=actualOrdinaryStationaryF2 U
    let E1:=actualFlagshipBareEll0432 [] row F1
    let E2:=fun p=>actualFlagshipBareEll0432 [] row F2 p+
      actualFlagshipBareEll1432 [] row U F1 p
    ∑ p:Paper.Lattice N×HistTwo×Fin 3,row.cdfine*F1 p*F2 p+E1 p*E2 p)/
    (Fintype.card ActualOrdinaryStationaryChannel:ℝ)

def actualFlagshipRepresentedTopQuartic432
    (row:ActualOrdinaryRowConstants)(A:FirstStationaryPotential N):ℝ:=
  actualFlagshipBareFineQuarticAtCenter432 [] row 0 A

def actualFlagshipTopC3Residual432
    (row:ActualOrdinaryRowConstants)(A:FirstStationaryPotential N):ℝ:=
  actualFlagshipWilsonTopCubic432 A-actualFlagshipRepresentedTopCubic432 row A

def actualFlagshipTopC4Residual432
    (row:ActualOrdinaryRowConstants)(new3:ActualFlagshipC3LiftedBank432)
    (A:FirstStationaryPotential N):ℝ:=
  actualFlagshipWilsonTopQuartic432 A-actualFlagshipRepresentedTopQuartic432 row A-
    actualOrdinaryClassicalC3QuarticComplete432
      (actualClassicalC3NextPrior432 (M:=N) new3) A

structure ActualFlagshipWilsonTopFamily432 where
  period:ℕ→ℕ+
  grows:Tendsto (fun i=>(period i).val) atTop atTop

def actualFlagshipTopC3Mesh432
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipWilsonTopFamily432)
    (z:Fin 2→Fin 4→ℤ)(a:Fin 3→Fin 4)(c:Fin 3→Fin 3)(i:ℕ):ℝ:=
  let z':Fin 2→Paper.Lattice (S.period i):=fun j μ=>(z j μ:ZMod (S.period i).val)
  let B:=fun j:Fin 3=>actualOrdinaryOutputUnit432 ((Fin.lastCases 0 z' j,a j),c j)
  let R:=actualFlagshipTopC3Residual432 (N:=S.period i) row
  (∑ K:Finset (Fin 3),(-1:ℝ)^(3-K.card)*R (∑ j∈K,B j))/6

def actualFlagshipTopC3Lifted432
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipWilsonTopFamily432):
    ActualFlagshipC3LiftedBank432:=
  actualStationaryC3LiftedCover432
    (fun z a c=>limUnder atTop (actualFlagshipTopC3Mesh432 row S z a c))

def actualFlagshipTopC4Mesh432
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipWilsonTopFamily432)
    (new3:ActualFlagshipC3LiftedBank432)
    (z:Fin 3→Fin 4→ℤ)(a:Fin 4→Fin 4)(c:Fin 4→Fin 3)(i:ℕ):ℝ:=
  let z':Fin 3→Paper.Lattice (S.period i):=fun j μ=>(z j μ:ZMod (S.period i).val)
  let B:=fun j:Fin 4=>actualOrdinaryOutputUnit432 ((Fin.lastCases 0 z' j,a j),c j)
  let R:=actualFlagshipTopC4Residual432 (N:=S.period i) row new3
  (∑ K:Finset (Fin 4),(-1:ℝ)^(4-K.card)*R (∑ j∈K,B j))/24

def actualFlagshipTopC4Lifted432
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipWilsonTopFamily432)
    (new3:ActualFlagshipC3LiftedBank432):ActualFlagshipC4LiftedBank432:=
  actualStationaryC4LiftedCover432
    (fun z a c=>limUnder atTop (actualFlagshipTopC4Mesh432 row S new3 z a c))

/-- Actual represented Wilson initialization. History is empty
but the two prior correction banks are not postulated zero.
The true old row, actual growing periods and coupled lift
must satisfy the source matching and absolute proof. -/
def actualFlagshipBareRectWilsonInitial432
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipWilsonTopFamily432):
    ActualFlagshipBareRectHistoryState432:=
  let new3:=actualFlagshipTopC3Lifted432 row S
  ([],new3,actualFlagshipTopC4Lifted432 row S new3)

def actualFlagshipBareRectWilsonChronological432
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipWilsonTopFamily432)
    (stages:List ActualFlagshipBareRectStage432):ActualFlagshipBareRectHistoryState432:=
  stages.foldl actualFlagshipBareRectAdvance432 (actualFlagshipBareRectWilsonInitial432 row S)

def actualFlagshipBareRectWilsonPrior3_432 {M:ℕ+}
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipWilsonTopFamily432)
    (stages:List ActualFlagshipBareRectStage432):
    ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC3Record M:=
  actualClassicalC3NextPrior432 (actualFlagshipBareRectWilsonChronological432 row S stages).2.1

def actualFlagshipBareRectWilsonPrior4_432 {M:ℕ+}
    (row:ActualOrdinaryRowConstants)(S:ActualFlagshipWilsonTopFamily432)
    (stages:List ActualFlagshipBareRectStage432):
    ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→ActualOrdinaryClassicalC4Record M:=
  actualClassicalC4NextPrior432 (actualFlagshipBareRectWilsonChronological432 row S stages).2.2

end Step17Source.Occupied.Marked
