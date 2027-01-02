import ActualExplicitMeasuredSymmetricReadJan02
import ActualExplicitGaugeChartWithCopyQJan02

/-! Shape-only master chart. Each primitive read is tagged by a
literal singleton. Taking the comparison relation to be False
produces the actual native path/read/weight isomorphism between
arbitrary filled fields; no numeric equality, nonzero filtering,
or independent fit is assumed. Actual Used is chosen only after
the fixed structural branch labels and complete read metadata.
Source-only pending the native dependency closure. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.ExplicitMeasuredSymmetricReadJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.OriginalMeasuredSymmetricGraphJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
open XuGap.ActualOriginalMaskFrozenCommonFineJan02
variable {N M:ℕ+}{Key J:Type}[Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key J)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
variable (U U' V V':Config N.val)(W W':Config M.val)
variable (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
variable (assignment:Link N.val→List Read)
local notation "raw"=>fun e:Link N.val=>([.raw e]:List Read)
local notation "rep"=>fun e:Link N.val=>([.incoming e]:List Read)
local notation "coarse"=>fun e:Link M.val=>([.coarse e]:List Read)
local notation "col"=>fun e:Link N.val=>([.column e]:List Read)++
  rawColumnRead N M C.gaugeStep.L F raw coarse e
local notation "hsub"=>fun e b hb=>List.mem_append_right _ hb
local notation "hr"=>fun l h=>False.elim (h (.raw l) (by simp))
local notation "hv"=>fun l h=>False.elim (h (.incoming l) (by simp))
local notation "hc"=>fun l h=>False.elim (h (.coarse l) (by simp))

/-- Structural W bank transport even when NONE of the physical
link values agree. The stored sameReads/weight/lift fields
are unconditional; only numerical coefficient agreement
has the (here false) read premise. -/
def actualExplicitMasterWickJan02 (ω:ℂ):=
  actualExplicitMeasuredSymmetricWickRead T prior U U' V V' W W'
    assigned F d0 χ raw rep assignment col rep coarse
    (agree:=fun _=>False) hsub hr hv hv hc ω

def actualExplicitMasterGraphJan02 (ω:ℂ):=
  actualExplicitMeasuredSymmetricGraphRead T prior U U' V V' W W'
    assigned F d0 χ raw rep assignment col rep coarse
    (agree:=fun _=>False) hsub hr hv hv hc ω

def actualExplicitMasterContourJan02 (ω:ℂ):=
  actualExplicitMeasuredSymmetricContourRead T prior U U' V V' W W'
    assigned F d0 χ raw rep assignment col rep coarse
    (agree:=fun _=>False) hsub hr hv hv hc ω

def actualExplicitMasterTrialFlatJan02 (ω:ℂ):=
  actualExplicitMeasuredSymmetricTrialFlatRead T prior U U' V V' W W'
    assigned F d0 χ raw rep assignment col coarse
    (agree:=fun _=>False) hr hv hc ω

/-- Retain the exact same raw/flat path square, not a new
arbitrary finite pairing, for the structural scalar key bank. -/
theorem actualExplicitMasterTrialPairJan02 (ω:ℂ)(i:SpinCompression N M)
    (p:((actualExplicitMeasuredMaskedBank T prior U V W assigned F d0 χ
      raw rep assignment col rep coarse ω).contour.bank 0).Path i i):=
  actualExplicitMeasuredSymmetricTrialPairSquare T prior U U' V V' W W'
    assigned F d0 χ raw rep assignment col rep coarse
    (agree:=fun _=>False) hsub hr hv hv hc ω i p
end Step17Source.Occupied.Marked
