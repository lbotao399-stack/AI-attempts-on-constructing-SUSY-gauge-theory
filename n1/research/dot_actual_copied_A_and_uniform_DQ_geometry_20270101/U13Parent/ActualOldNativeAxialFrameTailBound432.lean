import ActualOldNativeAxialTailSquarePrice432

/-! Actual original local axial frame edge price for every
root r in the true rectangle and every ordered axis path.
Use the same extra positive edge, actual tail Stokes and
one fixed root frame; no numerical fit or weak fields.
Source-only. -/
noncomputable section
set_option maxHeartbeats 600000
set_option quotPrecheck false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def actualOldAxialFrame432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)
    (r x:ActualStationaryRectPoint432 p):SU2:=
  signedTransport U (actualOldFramePatchSite432 root p r) (actualOldFramePatchPath432 p o r x)

def actualOldAxialSlideUpper432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)
    (r x:ActualStationaryRectPoint432 p)(i:Fin 4):ℝ:=
  2*∑j:Fin 4,if o.symm i<o.symm j then
    ∑k:ActualRectAxisOccurrence432 p r x j,chord (plaquetteGroup U
      (actualOldFramePatchSite432 root p (actualOldAxialSlideFace432 p o r x i j k)) i j)
    else 0

/-- True tail after the i-axis prefix. Every later axis
prefix is the same actual rectangle physical point. -/
theorem actualOldAxialTailSquareBound432(U:Config n)(root:Site n)(p:ℕ)(o:FrameOrder)
    (r x:ActualStationaryRectPoint432 p)(t:Fin 4):
    signedSquarePrice U
      (endSigned (actualOldFramePatchSite432 root p r)
        (actualOldRectPrefixRoute432 p o r x t++
          axisRoute (o t) (actualRectAxisDifference432 p r x (o t))))
      (.inl (o t)) (actualOldRectAfterRoute432 p o r x t)≤
      actualOldAxialSlideUpper432 U root p o r x (o t):=by
  have h0:=actualOldRectPrefixNativeRead432 root p o r x 0
  have h1:=actualOldRectPrefixNativeRead432 root p o r x 1
  have h2:=actualOldRectPrefixNativeRead432 root p o r x 2
  have h3:=actualOldRectPrefixNativeRead432 root p o r x 3
  simp [actualOldRectPrefixRoute432,endSigned] at h0 h1 h2 h3
  unfold actualOldAxialSlideUpper432
  rw [←o.sum_comp]
  have ht:t=0∨t=1∨t=2∨t=3:=by omega
  rcases ht with rfl|rfl|rfl|rfl
  all_goals try simp only [Equiv.symm_apply_apply,Fin.sum_univ_four,actualOldRectPrefixRoute432,actualOldRectAfterRoute432]
  all_goals try simp only [show (0:Fin 4)<1 by decide,show (0:Fin 4)<2 by decide,show (0:Fin 4)<3 by decide,show (1:Fin 4)<2 by decide,show (1:Fin 4)<3 by decide,show (2:Fin 4)<3 by decide,show ¬(1:Fin 4)<0 by decide,show ¬(2:Fin 4)<0 by decide,show ¬(3:Fin 4)<0 by decide,show ¬(2:Fin 4)<1 by decide,show ¬(3:Fin 4)<1 by decide,show ¬(3:Fin 4)<2 by decide,lt_irrefl,if_true,if_false,zero_add,add_zero]
  all_goals try simp only [List.nil_append,List.append_nil,actualOldSignedSquarePriceAppend432,←endSigned_append,List.append_assoc]
  · rw [h1,h2,h3]
    linarith only [actualOldRectAxialLaterGroupPrice432 U root p o r x (o 0) (o 1),
      actualOldRectAxialLaterGroupPrice432 U root p o r x (o 0) (o 2),
      actualOldRectAxialLaterGroupPrice432 U root p o r x (o 0) (o 3)]
  · rw [h2,h3]
    linarith only [actualOldRectAxialLaterGroupPrice432 U root p o r x (o 1) (o 2),
      actualOldRectAxialLaterGroupPrice432 U root p o r x (o 1) (o 3)]
  · rw [h3]
    exact actualOldRectAxialLaterGroupPrice432 U root p o r x (o 2) (o 3)
  · simp [signedSquarePrice]
  · intro x hx; exact Finset.mem_univ x

/-- Prefix and tail are unchanged if exactly the t-axis coordinate advances. -/
theorem actualOldAxialOffAxisRoute432(p:ℕ)(o:FrameOrder)(r x x':ActualStationaryRectPoint432 p)(t:Fin 4)
    (h:∀j:Fin 4,j≠t→actualRectAxisDifference432 p r x' (o j)=actualRectAxisDifference432 p r x (o j)):
    actualOldRectPrefixRoute432 p o r x' t=actualOldRectPrefixRoute432 p o r x t ∧
    actualOldRectAfterRoute432 p o r x' t=actualOldRectAfterRoute432 p o r x t:=by
  fin_cases t <;> simp [actualOldRectPrefixRoute432,actualOldRectAfterRoute432,h]


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldAxialTailSquareBound432
#print axioms Step17Source.Occupied.Marked.actualOldAxialOffAxisRoute432
