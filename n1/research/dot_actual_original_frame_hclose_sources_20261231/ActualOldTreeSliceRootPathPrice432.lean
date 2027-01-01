import ActualOldRawRootPathComparison432
import ActualOldRawSignedPathTransport432

/-! Original (10.6) actual tree-slice link: concatenate genuine
root-to-endpoint tree paths and actual stored edge. All actual tree
reads are identity, so the root path holonomy is exactly the link.
Internal path uses same root; crossing is actual neighboring root.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairedGaugeFrame851
noncomputable section
open scoped BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldRouteChordFromReadCap432(U:Config n)(x:Site n)(γ:List Step)(D:ℝ)(hD:0≤D)
    (hRead:∀e∈actualRouteReads x γ,chord (U e)≤D):
    actualOldRoutePositiveChord432 U x γ≤(γ.length:ℝ)*D:=by
  induction γ generalizing x with
  | nil=>simp [actualOldRoutePositiveChord432]
  | cons s γ ih=>
    have hfirst:actualOldStoredStepChord432 U x s≤D:=by
      cases s <;> apply hRead <;> simp [actualRouteReads,actualOldStoredStepChord432]
    have hrest:∀e∈actualRouteReads (stepEnd x s) γ,chord (U e)≤D:=by
      intro e he
      apply hRead e
      simp [actualRouteReads,he]
    rw [actualOldRoutePositiveChord432,List.length_cons,Nat.cast_succ]
    linarith [ih (stepEnd x s) hrest]

theorem actualOldTreeSlicePathOne432(U:Config n)(x:Site n)(γ:List Step)
    (hTree:∀e∈actualRouteReads x γ,U e=1):
    signedTransport U x γ=1:=by
  have he:=actualTransportReads U (fun _=>1) x γ hTree
  rw [he]
  induction γ generalizing x with
  | nil=>rfl
  | cons s γ ih=>cases s <;> simp [signedTransport,stepUnit,ih]

theorem actualOldTreeSliceLinkRoute432(U:Config n)(x r0 r1:Site n)(i:Fin 4)
    (γ0 γ1:List Step)(hEnd0:endSigned r0 γ0=x)(hEnd1:endSigned r1 γ1=advance x i)
    (hTree0:∀e∈actualRouteReads r0 γ0,U e=1)(hTree1:∀e∈actualRouteReads r1 γ1,U e=1):
    let Γ:=γ0++[.inl i]++reverseGaugeRoute γ1
    endSigned r0 Γ=r1 ∧ signedTransport U r0 Γ=U (x,i):=by
  dsimp only
  constructor
  · rw [endSigned_append,endSigned_append,hEnd0]
    simp only [endSigned,stepEnd]
    rw [←hEnd1,actualGaugeReverseEnd]
  · rw [signedTransport_append,signedTransport_append,hEnd0]
    simp only [signedTransport,stepUnit,mul_one,endSigned,stepEnd]
    rw [←hEnd1,actualGaugeReverseTransport,actualOldTreeSlicePathOne432 U r0 γ0 hTree0,
      actualOldTreeSlicePathOne432 U r1 γ1 hTree1]
    simp

theorem actualOldTreeSliceInternalChord432(U:Config n)(x r:Site n)(i:Fin 4)
    (γ0 γ1:List Step)(hEnd0:endSigned r γ0=x)(hEnd1:endSigned r γ1=advance x i)
    (hTree0:∀e∈actualRouteReads r γ0,U e=1)(hTree1:∀e∈actualRouteReads r γ1,U e=1)
    (g:Site n→SU2)(Hcap:ℝ)
    (hPath:actualOldRoutePositiveChord432 (gaugeFrame g U) r
      (γ0++[.inl i]++reverseGaugeRoute γ1)≤Hcap):
    chord (U (x,i))≤Hcap:=by
  have ⟨he,hU⟩:=actualOldTreeSliceLinkRoute432 U x r r i γ0 γ1 hEnd0 hEnd1 hTree0 hTree1
  have hh:=actualOldRoutePositiveChordBound432 (gaugeFrame g U) r
    (γ0++[.inl i]++reverseGaugeRoute γ1)
  rw [gaugeFrameRoute,he,hU,nativeChordConjugate] at hh
  exact hh.trans hPath

theorem actualOldTreeSliceCrossingChord432(U:Config n)(x r0 r1:Site n)(i:Fin 4)
    (γ0 γ1:List Step)(hEnd0:endSigned r0 γ0=x)(hEnd1:endSigned r1 γ1=advance x i)
    (hTree0:∀e∈actualRouteReads r0 γ0,U e=1)(hTree1:∀e∈actualRouteReads r1 γ1,U e=1)
    (Q V:SU2)(Hcap:ℝ)
    (hPred:chord (Q*(signedTransport U r0 (γ0++[.inl i]++reverseGaugeRoute γ1))⁻¹)≤Hcap):
    chord (U (x,i)*V⁻¹)≤Hcap+chord (V*Q⁻¹):=by
  have ⟨he,hU⟩:=actualOldTreeSliceLinkRoute432 U x r0 r1 i γ0 γ1 hEnd0 hEnd1 hTree0 hTree1
  rw [hU,←nativeChordInv, mul_inv_rev,inv_inv] at hPred
  have hp:chord (U (x,i)*V⁻¹)≤chord (U (x,i)*Q⁻¹)+chord (Q*V⁻¹):=by
    have h:=nativeChordMul (U (x,i)*Q⁻¹) (Q*V⁻¹)
    simpa [mul_assoc] using h
  have hn:chord (Q*V⁻¹)=chord (V*Q⁻¹):=by rw [←nativeChordInv,mul_inv_rev,inv_inv]
  linarith

end
end Step17Source.Occupied.Marked
