import ActualFirstFlatSignedGradientColumn432
import ActualFirstAllChannelMeasuredAffineTable432
import OriginalActualNativeAdditiveAxialCurl851

/-! Literal actual flat reference dF contraction on physical
FineCol and all actual signed channels. Native to Paper cut
reindex is a finite equivalence, gradient circulation exactly
zero with true stored predecessor. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851
open scoped BigOperators
variable (N M:ℕ+)

def actualFirstFineNativeColEquiv432 (cutFine:Paper.Lattice (N*2)):
    (Link (N*2).val×Fin 3)≃FineCol N:=
  ((siteEquiv (N*2) cutFine).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)

theorem actualFirstNativePhysicalGradientReindex432
    (cutFine:Paper.Lattice (N*2))(u:Paper.Lattice (N*2)→Fin 3→ℝ)
    (q:Link (N*2).val×Fin 3):
    actualFirstPhysicalGradient432 N u (actualFirstFineNativeColEquiv432 N cutFine q)=
      gradient (fun x=>u (siteEquiv (N*2) cutFine x) q.2) q.1:=by
  simp [actualFirstFineNativeColEquiv432,actualFirstPhysicalGradient432,gradient,advance_equal]

theorem actualFirstNativeFaceClosed432 {n:ℕ}[NeZero n]
    (x:Site n)(i j:Fin 4):
    endSigned x (nativeSelectedFaceRoute i j)=x:=by
  simp only [nativeSelectedFaceRoute,endSigned,stepEnd]
  rw [advance_comm x j i,retreat_advance,retreat_advance]

variable {F B C K H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype H]
  [DecidableEq F][DecidableEq C]

theorem actualFirstFlatReferenceDFGradient432
    (cutFine:Paper.Lattice (N*2))
    (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
    (h:H)(p:F)(c:Fin 3)(hFlat:(X h).U=(fun _=>1))
    (u:Paper.Lattice (N*2)→Fin 3→ℝ):
    (∑ q:FineCol N,compoundActualCurvatureDerivative N M cutFine X h p c q*
      actualFirstPhysicalGradient432 N u q)=0:=by
  classical
  let e:=actualFirstFineNativeColEquiv432 N cutFine
  calc
    _=∑ q:Link (N*2).val×Fin 3,
        actualNativeCurvatureJet (fun _=>1) ((X h).fx p) ((X h).fμ p) ((X h).fν p)
          q.1 q.2 c*gradient (fun x=>u (siteEquiv (N*2) cutFine x) q.2) q.1:=by
      symm
      apply Fintype.sum_equiv e
      intro q
      rw [actualFirstNativePhysicalGradientReindex432 N cutFine u q]
      simp [e,actualFirstFineNativeColEquiv432,compoundActualCurvatureDerivative,hFlat]
    _=0:=actualFlatNativeCurvatureGradient432
      (fun x=>u (siteEquiv (N*2) cutFine x)) _ _ _ c
      (actualFirstNativeFaceClosed432 _ _ _)

section FirstActual
local notation "F₀"=>RegisteredFace (N*2).val
local notation "B₀"=>RegisteredBond M.val

/-- The actual rebuilt first same-tag flat reference bank indeed
has native identity U in every signed channel. The actual signed
stored field pull sends every identity (also inverse) to identity. -/
theorem actualFirstSignedFlatInputU432
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
    (centerMID:Paper.Lattice N)(centerOut:Paper.Lattice M)(R:ℕ)
    (h:ActualFirstSignedChannel432):
    (actualFirstSignedCopiedInput432 N M hc sc step v cutFine cutN cutOut
      centerMID centerOut (Paper.trivialField (N*2)) (Paper.trivialField M)
      (Paper.trivialField M) R h).U=(fun _=>1):=by
  funext e
  simp [actualFirstSignedCopiedInput432,registeredFirstInput,sourceConfig,
    actualFirstSignedFinePullFieldAt432,Paper.trivialField]
  split <;> rfl

/-- Actual full signed measured flat dF gradient contraction
vanishes for ANY physical gradient, including root-zero ones.
Use the actual flat input table and exact signed physical
column, not an independently assigned covariant tensor. -/
theorem actualFirstAllHMeasuredFlatDFGradient432
    (hc:ActualHardRowConstants)(sc:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
    (v:ActualPhysicalRowScalars)
    (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
    (centerMID:Paper.Lattice N)(centerOut:Paper.Lattice M)(R:ℕ)
    (h:ActualFirstSignedChannel432)(p:F₀)(c:Fin 3)
    (u:Paper.Lattice (N*2)→Fin 3→ℝ):
    let X:=actualFirstSignedCopiedInput432 N M hc sc step v cutFine cutN cutOut
      centerMID centerOut (Paper.trivialField (N*2)) (Paper.trivialField M)
      (Paper.trivialField M) R
    (∑ q:FineCol N,actualFirstSignedDF432 N M cutFine centerMID
      (Paper.trivialField (N*2)) X h p c q*actualFirstPhysicalGradient432 N u q)=0:=by
  dsimp
  unfold actualFirstSignedDF432
  rw [actualFirstFlatSignedColumnGradient432]
  exact actualFirstFlatReferenceDFGradient432 N M cutFine _ h p c
    (actualFirstSignedFlatInputU432 N M hc sc step v cutFine cutN cutOut
      centerMID centerOut R h)
    (fun x=>u (actualFirstSignedFineSiteAt432 N h centerMID x))

end FirstActual
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstFlatReferenceDFGradient432
#print axioms Step17Source.Occupied.HardTwo.actualFirstAllHMeasuredFlatDFGradient432
