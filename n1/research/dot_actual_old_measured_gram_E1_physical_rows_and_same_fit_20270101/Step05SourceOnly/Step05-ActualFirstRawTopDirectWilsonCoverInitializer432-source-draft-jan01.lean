import Step05ActualFirstRawTopDirectWilsonInitializer432

/-! Alternate literal actual physical RAW top cover initializer.
Its limiting coefficient is selected from the same actual growing
physical periods. No identification with missing old numerical
F1/F2/F3 definitions; actual coefficient convergence and coupled
lift correctness are separate original source theorems. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open Filter
open scoped BigOperators Topology

structure ActualFirstRawDirectPeriodFamily432 where
  period:ℕ→ℕ+
  grows:Tendsto (fun i=>(period i).val) atTop atTop
  cutFine:∀i,Paper.Lattice (period i*2)
  center:∀i,Paper.Lattice (period i)

def actualRawTopDirectPotentialUnit432(N:ℕ+)(cut:Paper.Lattice(N*2))
    (x:Paper.Lattice(N*2))(μ:Fin 4)(c:Fin 3):
    RawTopPhysicalPotential432 (N*2).val:=
  fun e a=>if e=((siteEquiv (N*2) cut).symm x,μ) ∧ a=c then 1 else 0

/-- Actual original polarization at the physical raw side 2N.
The last input is anchored at true Paper origin zero; every
numbered input retained even when coordinates coincide. -/
def actualRawTopDirectC3Mesh432(c:ActualHardRowConstants)(S:ActualFirstRawDirectPeriodFamily432)
    (z:Fin 2→Fin 4→ℤ)(a:Fin 3→Fin 4)(color:Fin 3→Fin 3)(i:ℕ):ℝ:=
  let N:=S.period i
  let z':Fin 2→Paper.Lattice(N*2):=fun j μ=>(z j μ:ZMod (N*2).val)
  let B:=fun j:Fin 3=>actualRawTopDirectPotentialUnit432 N (S.cutFine i)
    (Fin.lastCases 0 z' j) (a j) (color j)
  let R:=actualRawTopDirectResidualC3_432 N c (S.cutFine i) (S.center i)
  (∑ K:Finset (Fin 3),(-1:ℝ)^(3-K.card)*R (∑j∈K,B j))/6

def actualRawTopDirectC3Lifted432(c:ActualHardRowConstants)(S:ActualFirstRawDirectPeriodFamily432):
    ActualFlagshipC3LiftedBank432:=
  actualStationaryC3LiftedCover432
    (fun z a color=>limUnder atTop (actualRawTopDirectC3Mesh432 c S z a color))

def actualRawTopDirectC4Mesh432(c:ActualHardRowConstants)(S:ActualFirstRawDirectPeriodFamily432)
    (new3:ActualFlagshipC3LiftedBank432)
    (z:Fin 3→Fin 4→ℤ)(a:Fin 4→Fin 4)(color:Fin 4→Fin 3)(i:ℕ):ℝ:=
  let N:=S.period i
  let z':Fin 3→Paper.Lattice(N*2):=fun j μ=>(z j μ:ZMod (N*2).val)
  let B:=fun j:Fin 4=>actualRawTopDirectPotentialUnit432 N (S.cutFine i)
    (Fin.lastCases 0 z' j) (a j) (color j)
  let R:=fun A=>actualRawTopDirectResidualC4_432 N c (S.cutFine i) (S.center i) A new3
  (∑ K:Finset (Fin 4),(-1:ℝ)^(4-K.card)*R (∑j∈K,B j))/24

def actualRawTopDirectC4Lifted432(c:ActualHardRowConstants)(S:ActualFirstRawDirectPeriodFamily432):
    ActualFlagshipC4LiftedBank432:=
  let new3:=actualRawTopDirectC3Lifted432 c S
  actualStationaryC4LiftedCover432
    (fun z a color=>limUnder atTop (actualRawTopDirectC4Mesh432 c S new3 z a color))

end Step17Source.Occupied.Marked
