import Step05ActualNativeX0ActualColumns432

/-! The same genuine complete sampled flat frame response in the
original X0 fine column is period-independent once the true bounded
lifted stored-read roster and actual member/sample labels are fixed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I D:Type}[Fintype I][Nonempty I][Fintype D]

theorem rawTopNativeCanonicalX0FineColumnPeriod432(P:ℕ)(hn:2*P<n)(hm:2*P<m)
    (q:RawTopNativeLiftedJetSlot432)(hq:∀j,|q.1.1 j|≤(P:ℤ))
    (r:LiftVector)(lift:I→LiftVector)(i:I)(c:Fin 3)(idx:D→I)
    (hDesc:∀i j:I,∀o:FrameOrder,∀d∈rawTopNativeLiftedPathDescriptors432
      (rawTopNativeLiftedPathEnd432 r (canonicalRoute (lift i))) (actualOrderedLiftRoute o (lift j-lift i)),
      ∀k,|d.1.1 k|≤(P:ℤ)):
    let R:=fun j=>rawTopNativeCanonicalLiftFrameResponse432 n r lift q j c
    let S:=fun j=>rawTopNativeCanonicalLiftFrameResponse432 m r lift q j c
    (-R i+(Fintype.card D:ℝ)⁻¹*(∑d:D,R (idx d)))=
      (-S i+(Fintype.card D:ℝ)⁻¹*(∑d:D,S (idx d))):=by
  intro R S
  have he(j:I):R j=S j:=rawTopNativeCrossPeriodCanonicalFrameResponse432 P hn hm q hq r lift j c (hDesc j)
  have heq:R=S:=funext he
  rw [heq]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCanonicalX0FineColumnPeriod432
