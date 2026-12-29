import XuGap.ActualStationaryLocalCorrectedFundamental944

/-! True corrected physical magnetic path read by the original
fundamental Config interface on a complete local shared query roster.
Negative orientation uses the positive forward-edge base deck k−w.
No global corrected physical Configuration is assumed. -/
namespace XuGap.ActualStationaryCorrectedPathRead944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.NativePTransitions947
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryFundamentalPath944
open XuGap.ActualStationaryFundamentalDeckCorrection944
open XuGap.ActualStationaryFundamentalDeckWord944
open XuGap.ActualStationaryNativeFundamentalDeckWord944
open XuGap.ActualStationaryLocalCorrectedFundamental944
open XuGap.ActualStationaryPathQueryRead948
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable {n:ℕ} [NeZero n] {I:Type*}

def positiveBaseDeck (k:Shift) (e:DeckEdge):Shift:=if e.forward then k else k-e.w

theorem correctedPhysicalStep (A B:Config n) (x:FlatSite n) (s:Step) (k:Shift)
    (hread:B (forwardQuery x s)=
      trueCoverLink A (forwardQuery x s).1 (forwardQuery x s).2
        (positiveBaseDeck k (actualDeckEdge A x s))):
    physical k (actualDeckEdge A x s)=fundamentalStep B x s:=by
  by_cases hs:(turnStep s).2=true
  · unfold physical actualDeckEdge fundamentalStep carry
    simp only [hs,if_true,forwardQuery]
    unfold trueCoverLink positiveBaseDeck actualDeckEdge at hread
    simp only [hs,if_true,forwardQuery] at hread
    exact hread.symm
  · have hf:(turnStep s).2=false:=Bool.eq_false_of_not_eq_true hs
    unfold physical actualDeckEdge fundamentalStep carry
    simp only [hf,Bool.false_eq_true,if_false,forwardQuery]
    unfold trueCoverLink positiveBaseDeck actualDeckEdge at hread
    simp only [hf,Bool.false_eq_true,if_false,forwardQuery] at hread
    exact congrArg (fun z:SU2=>z⁻¹) hread.symm

def coversPath (A:Config n) (q:I→Query n) (d:I→Shift):Shift→FlatSite n→List Step→Prop
 | _,_,[]=>True
 | k,x,s::l=>
    (∃ i,q i=forwardQuery x s ∧ d i=positiveBaseDeck k (actualDeckEdge A x s)) ∧
    coversPath A q d (nextDeck k (actualDeckEdge A x s)) (torusShift n x (stepVector s)) l

theorem truePhysicalPath_locallyRead (A:Config n) (q:I→Query n) (d:I→Shift)
    (hd:∀ i j,q i=q j→d i=d j) (k:Shift) (x:FlatSite n) (l:List Step)
    (hc:coversPath A q d k x l):
    physicalWord k (actualDeckRoster A x l)=fundamentalPath (localCorrected A q d) x l:=by
  induction l generalizing k x with
  | nil=>rfl
  | cons s l ih=>
    obtain ⟨⟨i,hi,hdi⟩,ht⟩:=hc
    have he:(localCorrected A q d) (forwardQuery x s)=
      trueCoverLink A (forwardQuery x s).1 (forwardQuery x s).2
        (positiveBaseDeck k (actualDeckEdge A x s)):=by
      rw [←hi,←hdi]
      exact localCorrected_at A q d hd i
    simp only [actualDeckRoster,physicalWord,fundamentalPath,pathProduct]
    rw [correctedPhysicalStep A (localCorrected A q d) x s k he,ih _ _ ht]
    rfl

end
end XuGap.ActualStationaryCorrectedPathRead944
#print axioms XuGap.ActualStationaryCorrectedPathRead944.correctedPhysicalStep
#print axioms XuGap.ActualStationaryCorrectedPathRead944.truePhysicalPath_locallyRead
