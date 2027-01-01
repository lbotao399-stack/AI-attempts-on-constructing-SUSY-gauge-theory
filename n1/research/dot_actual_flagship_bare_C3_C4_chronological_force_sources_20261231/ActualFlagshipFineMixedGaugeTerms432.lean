import ActualFlagshipPhysicalPathMixedGauge432
import ActualFirstPhysicalCoverRectangle432

/-! True actual fine plaquette and one transported ell coefficient
mixed gauge identity, before any path coefficient summation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N:ℕ+}

theorem actualFlagshipFinePlaquetteMixedGauge432
    (A:FirstStationaryPotential N)(u:ActualJointGaugeSite432 N→ℝ)
    (p:Paper.Lattice N×HistTwo×Fin 3):
    let r:=actualOrdinaryJointRfine432 u
    let b:=actualFlagshipMixedGaugeFine432 A u
    actualOrdinaryStationaryF2 (A+r) p-actualOrdinaryStationaryF2 A p-
      actualOrdinaryStationaryF2 r p+actualOrdinaryStationaryF1 b p=
      actualOrdinaryColorBracket (fun c=>u (p.1,c))
        (fun c=>actualOrdinaryStationaryF1 A (p.1,p.2.1,c)) p.2.2:=by
  dsimp only
  have h:=actualFlagshipPathMixedGauge432 A u p.1
    (actualOrdinaryStationaryPlaquette p.2.1) p.2.2
  simp only [actualOrdinaryStationaryPlaquetteClosed432] at h
  unfold actualOrdinaryStationaryF2 actualOrdinaryStationaryF1
  rw [h]
  simp [actualFlagshipColorBracketExplicit432]
  split <;> try split <;> ring

/-- One actual transported ell second row coefficient, without
the scalar Fourier weight. The complete true canonical lifted
path and actual target curvature/root remain in this expression. -/
def actualFlagshipBasedEllSecondTerm432
    (A:FirstStationaryPotential N)(x:Paper.Lattice N)(z:LiftVector)
    (q:HistTwo)(c:Fin 3):ℝ:=
  actualOrdinaryStationaryF2 A (actualOrdinaryPeriodicLift x z,q,c)+
    actualOrdinaryColorBracket
      (fun a=>actualStationaryLinearPathIntegral A a x (canonicalRoute z))
      (fun a=>actualOrdinaryStationaryF1 A (actualOrdinaryPeriodicLift x z,q,a)) c

/-- Literal termwise mixed covariance. The target root y is the
true physical lifted endpoint, matching the actual canonical
route. hEnd is exactly the selected route's endpoint receipt;
it is not a numerical derivative or force premise. -/
theorem actualFlagshipBasedEllSecondTermMixedGauge432
    (A:FirstStationaryPotential N)(u:ActualJointGaugeSite432 N→ℝ)
    (x:Paper.Lattice N)(z:LiftVector)(q:HistTwo)(c:Fin 3)
    (hEnd:actualOccupiedPaperRouteEnd x (canonicalRoute z)=actualOrdinaryPeriodicLift x z):
    let r:=actualOrdinaryJointRfine432 u
    let b:=actualFlagshipMixedGaugeFine432 A u
    let y:=actualOrdinaryPeriodicLift x z
    actualFlagshipBasedEllSecondTerm432 (A+r) x z q c-
      actualFlagshipBasedEllSecondTerm432 A x z q c-
      actualFlagshipBasedEllSecondTerm432 r x z q c+
      actualOrdinaryStationaryF1 b (y,q,c)=
      actualOrdinaryColorBracket (fun d=>u (x,d))
        (fun d=>actualOrdinaryStationaryF1 A (y,q,d)) c:=by
  dsimp only
  let r:=actualOrdinaryJointRfine432 u
  let y:=actualOrdinaryPeriodicLift x z
  have hF:=actualFlagshipFinePlaquetteMixedGauge432 A u (y,q,c)
  have hGauge:actualOrdinaryStationaryF1 r=0:=actualOrdinaryStationaryF1Gauge432 u
  have hAdd:∀d,actualOrdinaryStationaryF1 (A+r) (y,q,d)=
      actualOrdinaryStationaryF1 A (y,q,d)+actualOrdinaryStationaryF1 r (y,q,d):=by
    intro d
    exact actualFlagshipPathLinearAdd432 A r d y (actualOrdinaryStationaryPlaquette q)
  have hRoute:(fun d=>actualStationaryLinearPathIntegral r d x (canonicalRoute z))=
      (fun d=>u (x,d)-u (y,d)):=by
    funext d
    rw [actualOrdinaryRfinePathTelescopes432,hEnd]
  unfold actualFlagshipBasedEllSecondTerm432
  change _=_
  simp_rw [actualFlagshipPathLinearAdd432,hAdd,hGauge,Pi.zero_apply,add_zero]
  rw [hRoute]
  simp only [actualFlagshipColorBracketExplicit432] at hF ⊢
  split <;> try split <;> nlinarith only [hF]

/-- The actual canonical cover endpoint has the exact lifted
physical coordinate, so no separate endpoint assumption remains. -/
theorem actualFlagshipBareEllCanonicalEndpoint432
    (x:Paper.Lattice N)(z:LiftVector):
    actualOccupiedPaperRouteEnd x (canonicalRoute z)=actualOrdinaryPeriodicLift x z:=by
  rw [actualPhysicalCanonicalEndCover432]
  rfl

end Step17Source.Occupied.Marked
