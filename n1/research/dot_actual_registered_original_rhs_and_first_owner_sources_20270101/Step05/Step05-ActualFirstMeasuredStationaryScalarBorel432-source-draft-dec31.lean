import Step05ActualFirstMeasuredStationaryGraphBorel432
import ActualStationaryScalarHav432
import ActualStationaryScalarCompensationPath432

/-! Actual fixed measured negative compression log tensor R and
modified gauge unit metric Jcl numerical pair paths evaluated
on repaired coarse Wstar. Same true H/translation/color average;
raw Scl is a different source kept separately. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N:ℕ+}
variable (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))(z0:Z)
variable (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N)

theorem actualFirstStationaryScalarPairBorel432 (u:Paper.Lattice N)(p:ActualStationaryScalarKey inc u):
    Measurable (fun z=>actualStationaryScalarPairValue inc (U z) B u p):=by
  unfold actualStationaryScalarPairValue
  exact Finset.measurable_sum _ (fun colors _=>measurable_const.mul
    (Finset.measurable_prod _ (fun q _=>actualFirstStationaryBasedValueBorel432 U hU u
      (actualStationaryScalarHit inc u p q) (colors q))))

theorem actualFirstStationaryHistoryUnitPairBorel432
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(u:Paper.Lattice N)(p:ActualStationaryFirstUnitKey):
    Measurable (fun z=>actualStationaryHistoryUnitPairValue gaugeHs σ (U z) u p):=by
  unfold actualStationaryHistoryUnitPairValue
  exact measurable_const.mul (Finset.measurable_sum _ (fun c _=>
    (actualFirstStationaryBasedValueBorel432 U hU u (actualStationaryFirstUnitLeft p) c).mul
      (actualFirstStationaryBasedValueBorel432 U hU u (actualStationaryFirstUnitRight p) c)))

variable (cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)

def actualFirstHeldStationaryAveragedR432 (keep:Finset (ActualFirstStationaryScalarRootKey inc)):
    ActualHeldPathFamily Z (Slot N) (Slot N):=
  ⟨actualStationaryScalarAveragedRBank inc B (U z0) cut stride a keep,
    fun z=>(actualStationaryScalarAveragedRBank inc B (U z) cut stride a keep).coef⟩

theorem actualFirstHeldStationaryAveragedRAt432 (keep:Finset (ActualFirstStationaryScalarRootKey inc))(z:Z):
    (actualFirstHeldStationaryAveragedR432 U z0 inc B cut stride a keep).at z=
      actualStationaryScalarAveragedRBank inc B (U z) cut stride a keep:=rfl

theorem actualFirstHeldStationaryAveragedRBorel432 (keep:Finset (ActualFirstStationaryScalarRootKey inc)):
    actualHeldPathBorel432 (actualFirstHeldStationaryAveragedR432 U z0 inc B cut stride a keep):=by
  intro i j p
  let k:=p.val
  exact measurable_const.mul (actualFirstStationaryScalarPairBorel432
    (fun z=>actualStationaryHPullField k.2.1 k.1 (U z))
    (actualFirstStationaryHPullLinkBorel432 U hU k.2.1 k.1)
    inc (actualStationaryScalarColorReality B) k.2.2.val.1 k.2.2.val.2)

def actualFirstHeldStationaryAveragedJ432 (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (keep:Finset (ActualFirstStationaryUnitRootKey N)):ActualHeldPathFamily Z (Slot N) (Slot N):=
  ⟨actualStationaryScalarAveragedJBank gaugeHs σ (U z0) cut stride a keep,
    fun z=>(actualStationaryScalarAveragedJBank gaugeHs σ (U z) cut stride a keep).coef⟩

theorem actualFirstHeldStationaryAveragedJAt432(gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (keep:Finset (ActualFirstStationaryUnitRootKey N))(z:Z):
    (actualFirstHeldStationaryAveragedJ432 U z0 cut stride a gaugeHs σ keep).at z=
      actualStationaryScalarAveragedJBank gaugeHs σ (U z) cut stride a keep:=rfl

theorem actualFirstHeldStationaryAveragedJBorel432 (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (keep:Finset (ActualFirstStationaryUnitRootKey N)):
    actualHeldPathBorel432 (actualFirstHeldStationaryAveragedJ432 U z0 cut stride a gaugeHs σ keep):=by
  intro i j p
  let k:=p.val
  exact measurable_const.mul (actualFirstStationaryHistoryUnitPairBorel432
    (fun z=>actualStationaryHPullField k.2.1 k.1 (U z))
    (actualFirstStationaryHPullLinkBorel432 U hU k.2.1 k.1)
    gaugeHs σ k.2.2.val.1 k.2.2.val.2)

/-- Literal positive root scalar, first Iin=0. R/J follow repaired
Wstar; relative compression Log follows W/X/Us; Scl follows the
raw physical coarse W, not repaired Wstar. uf is the one actual
measured stationary scalar, not a new fit here. -/
def actualFirstHeldPositiveScalar432
    (R Jcl Log Scl:ActualHeldPathFamily Z (Slot N) (Slot N))(uf:ℂ):
    ActualHeldPathFamily Z (Slot N) (Slot N):=
  actualHeldPathAdd432 (actualHeldPathAdd432 (actualHeldPathAdd432 R (actualHeldPathScale432 (-uf) Jcl)) Log)
    (actualHeldPathScale432 uf Scl)

theorem actualFirstHeldPositiveScalarAt432
    (R Jcl Log Scl:ActualHeldPathFamily Z (Slot N) (Slot N))(uf:ℂ)(z:Z):
    (actualFirstHeldPositiveScalar432 R Jcl Log Scl uf).at z=
      actualStationaryPositiveScalarPath432 (R.at z) (Jcl.at z) (Log.at z) (Scl.at z) uf:=by
  simp only [actualFirstHeldPositiveScalar432,actualHeldPathAddAt432,actualHeldPathScaleAt432,
    actualStationaryPositiveScalarPath432,actualStationaryIoutPath432]

theorem actualFirstHeldPositiveScalarBorel432
    (R Jcl Log Scl:ActualHeldPathFamily Z (Slot N) (Slot N))(uf:ℂ)
    (hR:actualHeldPathBorel432 R)(hJ:actualHeldPathBorel432 Jcl)(hLog:actualHeldPathBorel432 Log)
    (hS:actualHeldPathBorel432 Scl):actualHeldPathBorel432 (actualFirstHeldPositiveScalar432 R Jcl Log Scl uf):=
  actualHeldPathAddBorel432 _ _
    (actualHeldPathAddBorel432 _ _ (actualHeldPathAddBorel432 _ _ hR
      (actualHeldPathScaleBorel432 _ _ hJ)) hLog) (actualHeldPathScaleBorel432 _ _ hS)


end
end Step17Source.Occupied.Marked
