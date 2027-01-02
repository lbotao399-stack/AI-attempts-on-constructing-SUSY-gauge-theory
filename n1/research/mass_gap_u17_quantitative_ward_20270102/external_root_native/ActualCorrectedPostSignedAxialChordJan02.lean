import ActualStationaryCenteredIncidenceCandidateJan02
import ActualOldNativeAxialEdgeWeakFromPlaquettes432

/-! Signed centered axial protection: both positive and negative
suffix steps test their literal stored lower positive face.
At the negative j-block cancellation the new frame is the
actual adjacent inverse cancellation, not an arbitrary lift.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
local instance : NormedAddCommGroup Mat2 := Matrix.frobeniusNormedAddCommGroup
variable {n:ℕ}[NeZero n]

def actualCorrectedSignedSuffixFacesJan02(x:Site n):List Step→List (Site n×Fin 4)
  | []=>[]
  | s::p => (match s with | .inl i=>(x,i) | .inr i=>(retreat x i,i)) ::
      actualCorrectedSignedSuffixFacesJan02 (stepEnd x s) p

theorem actualCorrectedSignedSuffixPriceJan02
    (U:Config n)(x:Site n)(j:Fin 4)(p:List Step)(T:ℝ)(hT:0≤T)
    (hGood:∀e∈actualCorrectedSignedSuffixFacesJan02 x p,
      chord (plaquetteGroup U e.1 j e.2)≤T):
    signedSquarePrice U x (.inl j) p≤2*T*p.length:=by
  induction p generalizing x with
  | nil=>simp [signedSquarePrice]
  | cons s p ih =>
    let e:Site n×Fin 4:=match s with | .inl i=>(x,i) | .inr i=>(retreat x i,i)
    have he:chord (plaquetteGroup U e.1 j e.2)≤T:=
      hGood e (by simp [actualCorrectedSignedSuffixFacesJan02,e])
    have hs:squarePrice U x (.inl j) s≤2*T:=by
      have hEq: squarePrice U x (.inl j) s=‖plaquette U e.1 j e.2-1‖:=by
        cases s <;> rfl
      rw [hEq]
      have hu:plaquette U e.1 j e.2=fundamental (plaquetteGroup U e.1 j e.2):=by
        simp [plaquette,plaquetteGroup,fund_mul,fund_inv,Matrix.mul_assoc,Matrix.star_eq_conjTranspose]
      rw [hu]
      change XuGap.ActualNativeNonabelianPathStokes948.chord (plaquetteGroup U e.1 j e.2) 1≤_
      rw [actualOldNativeFrobChordPhysical432]
      exact (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans
        (mul_le_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) hT)
    have ht:=ih (stepEnd x s) (fun e h=>hGood e (by simp [actualCorrectedSignedSuffixFacesJan02,h]))
    simp only [signedSquarePrice,List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith only [hs,ht]

/-- The exact literal centered-path adjacent frame proof supplies hNew:
when its signed j digit is negative the appended positive step
cancels the final inverse j step; no half-period wrap is allowed
in the protected finite rectangle. Both signed suffix orientations
are paid using the listed positive face corners. -/
theorem actualCorrectedSignedAxialEdgeChordJan02(U:Config n)(g:Site n→SU2)
    (root x:Site n)(j:Fin 4)(prefix tail:List Step)
    (hx:endSigned root (prefix++tail)=x)
    (hOld:g x=signedTransport U root (prefix++tail))
    (hNew:g (advance x j)=signedTransport U root (prefix++(.inl j)::tail))
    (T:ℝ)(hT:0≤T)
    (hGood:∀e∈actualCorrectedSignedSuffixFacesJan02 (endSigned root prefix) tail,
      chord (plaquetteGroup U e.1 j e.2)≤T):
    chord (actualOldLocalGaugeField432 g U (x,j))≤2*T*tail.length:=by
  rw [actualOldLocalGaugeField432,hOld,hNew]
  have h:=signedStokesChord U (endSigned root prefix) (.inl j) tail
  have hc:XuGap.ActualNativeNonabelianPathStokes948.chord
      (signedTransport U root (prefix++tail)*U (x,j))
      (signedTransport U root (prefix++(.inl j)::tail))≤
      signedSquarePrice U (endSigned root prefix) (.inl j) tail:=by
    rw [signedTransport_append,signedTransport_append,mul_assoc,
      XuGap.ActualNativeNonabelianPathStokes948.chord_left,
      XuGap.ActualNativeSignedPathStokes948.chord_symm]
    rw [←hx,endSigned_append]
    exact h
  exact (actualOldNativeFrobChordRelBound432 _ _).trans
    (hc.trans (actualCorrectedSignedSuffixPriceJan02 U (endSigned root prefix) j tail T hT hGood))
end Step17Source.Occupied.Marked
