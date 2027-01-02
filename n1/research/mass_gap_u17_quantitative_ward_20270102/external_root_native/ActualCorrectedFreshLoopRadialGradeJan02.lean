import ActualCorrectedFreshUnscaledGradesJan02
import ActualCProtectedOuterHeldJan02

/-! Direct numerical radial marker of the original C2/C3/C4
protected short source. Same actual A/h/V, exact original
argument arrays and original endpoint outer profile.
No new guard, no rescaling z, no extra beta on C2. -/
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (h:ActualOldOccupiedShortAxialHull432 N M)
variable (L:ℕ)(V:Config M.val)

def actualCOuterRadialFilledCoarseJan02(s:ℝ):Config M.val:=
  fun e=>if e∈h.coarse then
    actualFrameExpGroup (s • actualCOuterCoarseLog h V e)
    else 1

def actualCOuterRadialFilledFineJan02(z:A.used→ℝ)(s:ℝ):Config N.val:=
  fun e=>actualFrameExpGroup
    (s • (fun c=>if e∈h.fine then actualCOuterRotatedFineA A h L V z e c else 0))*
      centeredReplica L (actualCOuterRadialFilledCoarseJan02 h V s) e

theorem actualCOuterRadialFilledCoarseOneJan02:
    actualCOuterRadialFilledCoarseJan02 h V 1=actualCOuterFilledCoarse h V:=by
  funext e
  simp [actualCOuterRadialFilledCoarseJan02,actualCOuterFilledCoarse]

theorem actualCOuterRadialFilledFineOneJan02(z:A.used→ℝ):
    actualCOuterRadialFilledFineJan02 A h L V z 1=actualCOuterFilledFine A h L V z:=by
  funext e
  simp [actualCOuterRadialFilledFineJan02,actualCOuterFilledFine,
    actualCOuterRadialFilledCoarseOneJan02]

def actualCOuterRadialUnitEnergyJan02
    (R:ActualCScalarRecord N)(z:A.used→ℝ)(s:ℝ):ℂ:=
  actualCOuterUnitValue R
    (actualNativeFieldToPaper N A.cut (actualCOuterRadialFilledFineJan02 A h L V z s))

theorem actualCOuterRadialUnitEnergyOneJan02
    (R:ActualCScalarRecord N)(z:A.used→ℝ):
    actualCOuterRadialUnitEnergyJan02 A h L V R z 1=
      actualCOuterUnitValue R
        (actualNativeFieldToPaper N A.cut (actualCOuterFilledFine A h L V z)):=by
  rw [actualCOuterRadialUnitEnergyJan02,actualCOuterRadialFilledFineOneJan02]

/-- Exact original short physical profile supplies outer once,
before any Taylor source. Formal ζ scales the genuine C2
unscaled grades or genuine C3/C4 classical grades. -/
def actualCProtectedShortGradedMayerJan02
    (R:ActualCScalarRecord N)(β:ℂ)
    (profile:ActualCProtectedProfileArgs A h)
    (χout:ℝ→ℝ)(rout:ℝ)(z:A.used→ℝ)(ζ:ℂ):ℂ:=
  let outer:=actualCOuterProductDirect A h L V profile.args χout rout z
  let f:=actualCOuterRadialUnitEnergyJan02 A h L V R z
  match R with
  | .inl _=>actualCorrectedRadialUnscaledMayerJan02 f outer ζ
  | .inr _=>actualCorrectedRadialClassicalMayerJan02 f β outer ζ

theorem actualCProtectedShortGradedMayerOneJan02
    (R:ActualCScalarRecord N)(β:ℂ)
    (profile:ActualCProtectedProfileArgs A h)
    (χout:ℝ→ℝ)(rout:ℝ)(z:A.used→ℝ)
    (h0:actualOldShortTaylor432 (actualCOuterRadialUnitEnergyJan02 A h L V R z) 0=0)
    (h1:actualOldShortTaylor432 (actualCOuterRadialUnitEnergyJan02 A h L V R z) 1=0):
    actualCProtectedShortGradedMayerJan02 A h L V R β profile χout rout z 1=
      Complex.exp (actualCProtectedShortExponent A h L V R β profile χout rout z)-1:=by
  unfold actualCProtectedShortGradedMayerJan02 actualCProtectedShortExponent
  rcases R with r|r
  · rw [actualCorrectedRadialUnscaledMayerOneJan02 _ _ h0 h1]
    split <;> simp [actualCOuterExponentScale,actualCOuterRadialUnitEnergyOneJan02,*]
  · rw [actualCorrectedRadialClassicalMayerOneJan02 _ _ _ h0 h1]
    split <;> simp [actualCOuterExponentScale,actualCOuterRadialUnitEnergyOneJan02,*]

end
end Step17Source.Occupied.ExplicitRawC234Jan02
