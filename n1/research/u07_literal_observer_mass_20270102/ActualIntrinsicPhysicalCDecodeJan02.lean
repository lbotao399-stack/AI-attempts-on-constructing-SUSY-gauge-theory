import ActualIntrinsicTracePhysicalChartJan02
import ActualFreshCShortPhysicalSelectorJan02
import ActualCProtectedOuterHeldJan02
import ActualOldC234RawGuardCallbacksJan02

/-! Actual local C2/C3/C4 direct intrinsic key source.
The literal original short/raw branch is computed from
the same canonical physical seed and complete actual
record/declared support/read hull. No global p:GB. -/
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {N M:ℕ+}{I RR Q Seed:Type}
 [Fintype I][DecidableEq I][Fintype RR][DecidableEq Q][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)
variable (L:ℕ)(r Cj:ℝ)(record:Q→ActualCScalarRecord N)
variable (declared:(q:Q)→ActualCDeclaredGeometry A.cut (record q))
variable (extra:ActualCExtraShortRead (M:=M) L r Cj A.cut record declared)
variable (tree:Link N.val→Bool)(sites:Seed→Finset (NativeSite M.val))
variable (hull:Q→ActualOldOccupiedShortAxialHull432 N M)
variable (complete:∀q i,(A.w.loc i).1∈(declared q).rawReads→i∈A.used)

def actualIntrinsicCGuardGeometryJan02:ActualCRawGuardGeometry A (Q:=Q) where
  support q:=(declared q).support
  numerical q:=(declared q).numerical
  allPotentialU q:=(declared q).rawReads
  numericalIn q:=(declared q).numericalIn
  endpointIn q:=(declared q).endpointIn
  goodReadsIn q:=(declared q).flagIn
  completeUsed:=complete

/-- Restrict only the actual selected C key to singleton
Unit. The original full callback and selected local
callback have literally equal good/hard values whenever a
full roster receipt happens to be available. No new
numerical formula or discarded raw guard. -/
theorem actualIntrinsicCGuardSingletonReplayJan02
    (q:Q)(t:ℝ)(χhard:Link N.val→ℝ→ℝ)(z:A.used→ℝ):
    let G:=actualIntrinsicCGuardGeometryJan02 A record declared complete
    let Gq:=actualIntrinsicCGuardGeometryJan02 A (fun _:Unit=>record q)
      (fun _=>declared q) (fun _=>complete q)
    actualCRawGood A G t q z=actualCRawGood A Gq t () z∧
    actualCRawHard A G χhard q z=actualCRawHard A Gq χhard () z:=by
  exact ⟨rfl,rfl⟩

/-- True actual short/raw choice checked against the stored
intrinsic ticket branch, not a new choice of numerical grade.
Original C2 unscaled and C3/C4 beta are retained exactly. -/
def actualIntrinsicCMayerJan02
    (V:Config M.val)(v:ActualPhysicalRowScalars)(β:ℂ)
    (χhard:Link N.val→ℝ→ℝ)(χout:ℝ→ℝ)(CL:ℝ)(dout:ℕ)
    (q:Q)(shortStored:Bool)(z:A.used→ℝ):Option ℂ:=
  if shortStored=actualCScalarShort L r Cj A.cut record declared extra tree sites q then
    let U:=actualNativeFieldToPaper N A.cut (A.rawNative z)
    if shortStored then
      some (Complex.exp (actualCProtectedShortExponent A (hull q) L V (record q) β
        (actualCFreshProtectedProfileArgs A (hull q))
        (fun u=>χout (u^2)) (actualCOuterRadius CL dout r v) z)-1)
    else
      -- Only the SELECTED raw label requires all its actual
      -- raw coordinates. An outside unselected loop must
      -- never enlarge the single local Used set.
      if h:∀i,(A.w.loc i).1∈(declared q).rawReads→i∈A.used then
        let G:=actualIntrinsicCGuardGeometryJan02 A
          (fun _:Unit=>record q) (fun _=>declared q) (fun _=>h)
        let good:=actualCRawGood A G v.t () z
        let hard:=actualCRawHard A G χhard () z
        some (Complex.exp (selectedScalarExponent false good hard 0
          (match record q with | .inl _=>1 | .inr _=>β)
          (actualCOuterUnitValue (record q) U))-1)
      else none
  else none
/-- Presence depends only on the true original short/raw
decision, not a numerical probe or a zero Mayer value. -/
theorem actualIntrinsicCMayerPresenceJan02
    (V:Config M.val)(v:ActualPhysicalRowScalars)(β:ℂ)
    (χhard:Link N.val→ℝ→ℝ)(χout:ℝ→ℝ)(CL:ℝ)(dout:ℕ)
    (q:Q)(shortStored:Bool)(z z':A.used→ℝ):
    (actualIntrinsicCMayerJan02 A L r Cj record declared extra tree sites hull
      V v β χhard χout CL dout q shortStored z).isSome=
    (actualIntrinsicCMayerJan02 A L r Cj record declared extra tree sites hull
      V v β χhard χout CL dout q shortStored z').isSome:=by
  unfold actualIntrinsicCMayerJan02
  split
  · cases shortStored <;> (first | rfl | split <;> rfl)
  · rfl

end
end Step17Source.Occupied.ExplicitRawC234Jan02
