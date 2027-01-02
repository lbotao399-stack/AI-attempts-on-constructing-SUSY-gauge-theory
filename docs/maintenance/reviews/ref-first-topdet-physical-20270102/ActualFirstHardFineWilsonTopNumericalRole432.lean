import Step05ActualFirstRawTopWilsonC3C4Initializer432
import B7ActualOldChronologicalOneUsedClassical432
import ActualFirstSignedPhysicalStoredRead432

/-! Direct first raw hard-fine top C banks. The input period family
is genuine MID; the raw cover family is doubled once. Physical
signed root is the actual odd raw pivot, not the zero-pivot
H record used for full translation-summed coefficient generation.
Source candidate; no elaboration or new stationary fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable (N:ℕ+)
variable (row:ActualOrdinaryRowConstants)(topMID:ActualFlagshipWilsonTopFamily432)

def actualFirstHardFineWilsonTopC3Bank432
    (k:ActualClassicalC3CoverKey432 (N*2)×ActualStationaryHChannel):
    ActualOrdinaryClassicalC3Record (N*2):=
  actualClassicalC3NextPrior432
    (actualFlagshipTopC3Lifted432 row (actualFirstRawTopPeriodFamily432 topMID)) k

def actualFirstHardFineWilsonTopC4Bank432
    (k:ActualClassicalC4CoverKey432 (N*2)×ActualStationaryHChannel):
    ActualOrdinaryClassicalC4Record (N*2):=
  actualClassicalC4NextPrior432
    (actualFlagshipTopC4Lifted432 row (actualFirstRawTopPeriodFamily432 topMID)
      (actualFlagshipTopC3Lifted432 row (actualFirstRawTopPeriodFamily432 topMID))) k

/-- H already transformed the signed path, lower-positive-face
prefix and coefficient exactly once. Only the whole root is
translated to the actual physical affine signed root. The key
root before H is a genuine physical stored raw lattice root. -/
def actualFirstHardFinePhysicalC3Bank432 (cutN:Paper.Lattice N)
    (k:ActualClassicalC3CoverKey432 (N*2)×ActualStationaryHChannel):
    ActualOrdinaryClassicalC3Record (N*2):=
  {actualFirstHardFineWilsonTopC3Bank432 N row topMID k with
    root:=actualFirstSignedFineSiteAt432 N k.2 (cutN+1) k.1.1}
def actualFirstHardFinePhysicalC4Bank432 (cutN:Paper.Lattice N)
    (k:ActualClassicalC4CoverKey432 (N*2)×ActualStationaryHChannel):
    ActualOrdinaryClassicalC4Record (N*2):=
  {actualFirstHardFineWilsonTopC4Bank432 N row topMID k with
    root:=actualFirstSignedFineSiteAt432 N k.2 (cutN+1) k.1.1}

def actualFirstHardProtectProduct432
    (hard:Finset(Paper.Lattice (N*2)×Fin 4))
    (χ:Paper.Lattice (N*2)×Fin 4→ℝ):ℝ:=
  ∏e∈hard,χ e

/-- Raw/failed-long original one signed negative-log C factor.
A true original good test and full physical hard read list
belong to this source. A failed protector needs no evaluation. -/
def actualFirstHardFineTopC3ProtectedMayer432
    (r:ActualOrdinaryClassicalC3Record (N*2))(U:Paper.GaugeField (N*2))
    (β:ℂ)(good:Bool)(hard:Finset(Paper.Lattice (N*2)×Fin 4))
    (χ:Paper.Lattice (N*2)×Fin 4→ℝ):ℂ:=by
  classical
  let h:=actualFirstHardProtectProduct432 N hard χ
  exact if good && decide (h≠0)
    then Complex.exp (-β*(h:ℂ)*actualOldPriorC3UnitValue432 r U)-1 else 0
def actualFirstHardFineTopC4ProtectedMayer432
    (r:ActualOrdinaryClassicalC4Record (N*2))(U:Paper.GaugeField (N*2))
    (β:ℂ)(good:Bool)(hard:Finset(Paper.Lattice (N*2)×Fin 4))
    (χ:Paper.Lattice (N*2)×Fin 4→ℝ):ℂ:=by
  classical
  let h:=actualFirstHardProtectProduct432 N hard χ
  exact if good && decide (h≠0)
    then Complex.exp (-β*(h:ℂ)*actualOldPriorC4UnitValue432 r U)-1 else 0

/-- Short analytic worker's exact same physical record value.
The caller's original true outer profile governs its
unmasked continuation only on admitted common good hull. -/
def actualFirstHardFineTopC3ShortMayer432
    (r:ActualOrdinaryClassicalC3Record (N*2))(Uax:Paper.GaugeField (N*2))
    (β:ℂ)(outer:ℝ):ℂ:=
  if outer=0 then 0 else Complex.exp (-β*(outer:ℂ)*actualOldPriorC3UnitValue432 r Uax)-1
def actualFirstHardFineTopC4ShortMayer432
    (r:ActualOrdinaryClassicalC4Record (N*2))(Uax:Paper.GaugeField (N*2))
    (β:ℂ)(outer:ℝ):ℂ:=
  if outer=0 then 0 else Complex.exp (-β*(outer:ℂ)*actualOldPriorC4UnitValue432 r Uax)-1

end Step17Source.Occupied.Marked
