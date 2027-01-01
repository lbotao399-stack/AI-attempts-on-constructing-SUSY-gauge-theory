import ActualOldNativeAxialSlidePathInsert432
import ActualOldNativeAxialTailSquarePrice432
/-! Actual original local axial frame edge price for every
root r in the true rectangle and every ordered axis path.
Use the same extra positive edge, actual tail Stokes and
one fixed root frame; no numerical fit or weak fields.
Source-only. -/
noncomputable section
set_option maxHeartbeats 180000
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldNativeAxialLeftFrobBound432(F X Y:SU2):
    chord ((F*X)*(F*Y)⁻¹)≤XuGap.ActualNativeNonabelianPathStokes948.chord Y X:=by
  calc
    _≤XuGap.ActualNativeNonabelianPathStokes948.chord (F*X) (F*Y):=XuGap.ActualNativeGroupedPathPrice851.normalizedLeFrob (F*X) (F*Y)
    _=XuGap.ActualNativeNonabelianPathStokes948.chord X Y:=XuGap.ActualNativeNonabelianPathStokes948.chord_left X Y F
    _=_:=XuGap.ActualNativeSignedPathStokes948.chord_symm X Y

theorem actualOldNativeAxialSlidePathCore432(U:Config n)(y:Site n)(P S:List Step)(i:Fin 4)(d:ℤ):
    chord (signedTransport U y ((P++axisRoute i d)++S)*
      U (endSigned y ((P++axisRoute i d)++S),i)*
      (signedTransport U y ((P++axisRoute i (d+1))++S))⁻¹)≤
      signedSquarePrice U (endSigned y (P++axisRoute i d)) (.inl i) S:=by
  let A:=axisRoute i d
  let T:=P++A
  let z:=endSigned y T
  let F:=signedTransport U y T
  let X:=signedTransport U z S*stepUnit U (endSigned z S) (.inl i)
  let Y:=stepUnit U z (.inl i)*signedTransport U (stepEnd z (.inl i)) S
  have hnext:signedTransport U y ((P++axisRoute i (d+1))++S)=signedTransport U y (T++(.inl i)::S):=actualOldNativeAxialSlidePathInsert432 U y P S i d
  have hU:signedTransport U y (T++S)*U (endSigned y (T++S),i)=F*X:=by
    rw [signedTransport_append U y T S,endSigned_append y T S]
    dsimp only [F,X,z]
    rw [mul_assoc] <;> rfl
  have hV:signedTransport U y ((P++axisRoute i (d+1))++S)=F*Y:=by
    rw [hnext,signedTransport_append U y T]
    rfl
  change chord (signedTransport U y (T++S)*U (endSigned y (T++S),i)*(signedTransport U y ((P++axisRoute i (d+1))++S))⁻¹)≤signedSquarePrice U z (.inl i) S
  rw [hU,hV]
  have hBound:=actualOldNativeAxialLeftFrobBound432 F X Y
  have hSquare:XuGap.ActualNativeNonabelianPathStokes948.chord Y X≤signedSquarePrice U z (.inl i) S:=signedStokesChord U z (.inl i) S
  exact hBound.trans hSquare

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAxialSlidePathCore432
