import ActualCorrectedCompactPriceAgreeJan02

/-! Replay the positive envelope itself along the true original
physical path map. The three-map equality avoids any invalid
rfl through differing numeric powers or independent choice
of positive path labels. Native source candidate only. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {I J K Read:Type}

def ActualEnvelopeReplayJan02
    {A A' B B':ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A A')
    (v:ActualOldColorPathLiftIso432 A B)
    (v':ActualOldColorPathLiftIso432 A' B'):Prop :=
  ∀i j p,B.coeff i j (v.shape i j p)=B'.coeff i j (v'.shape i j (u.shape i j p))

namespace ActualEnvelopeReplayJan02
variable {A A' B B':ActualCountableColorPath I J Read}
variable (u:ActualOldColorPathLiftIso432 A A')
variable (v:ActualOldColorPathLiftIso432 A B)(v':ActualOldColorPathLiftIso432 A' B')
variable (h:ActualEnvelopeReplayJan02 u v v')

theorem abs:
    ActualEnvelopeReplayJan02 u
      (actualColorEnvelopeAbsIsoJan02 v) (actualColorEnvelopeAbsIsoJan02 v'):=by
  intro i j p
  change (fun c d=>(‖B.coeff i j (v.shape i j p) c d‖:ℂ))=_
  rw [h i j p]
  rfl

theorem scale (x y c:ℂ):
    ActualEnvelopeReplayJan02 (u.scale x y) (v.scale x c) (v'.scale y c):=by
  intro i j p
  exact congrArg (fun z=>c • z) (h i j p)

theorem adj:
    ActualEnvelopeReplayJan02 u.adj v.adj v'.adj:=by
  intro j i p
  exact congrArg Matrix.conjTranspose (h i j p)

theorem add {C C' D D':ActualCountableColorPath I J Read}
    (w:ActualOldColorPathLiftIso432 C C')
    (x:ActualOldColorPathLiftIso432 C D)(x':ActualOldColorPathLiftIso432 C' D')
    (k:ActualEnvelopeReplayJan02 w x x'):
    ActualEnvelopeReplayJan02 (u.add w) (v.add x) (v'.add x'):=by
  intro i j p
  rcases p with p|p
  · exact h i j p
  · exact k i j p

theorem mul {C C' D D':ActualCountableColorPath J K Read}
    (w:ActualOldColorPathLiftIso432 C C')
    (x:ActualOldColorPathLiftIso432 C D)(x':ActualOldColorPathLiftIso432 C' D')
    (k:ActualEnvelopeReplayJan02 w x x'):
    ActualEnvelopeReplayJan02 (u.mul w) (v.mul x) (v'.mul x'):=by
  intro i j p
  rcases p with ⟨l,p,q⟩
  change B.coeff i l (v.shape i l p)*D.coeff l j (x.shape l j q)=
    B'.coeff i l (v'.shape i l (u.shape i l p))*
      D'.coeff l j (x'.shape l j (w.shape l j q))
  rw [h i l p,k l j q]

theorem pow [DecidableEq I]
    {A A' B B':ActualCountableColorPath I I Read}
    (u:ActualOldColorPathLiftIso432 A A')
    (v:ActualOldColorPathLiftIso432 A B)(v':ActualOldColorPathLiftIso432 A' B')
    (h:ActualEnvelopeReplayJan02 u v v')(n:ℕ):
    ActualEnvelopeReplayJan02 (u.pow n) (v.pow n) (v'.pow n):=by
  induction n with
  | zero=>intro i j p;rfl
  | succ n ih=>exact mul u v v' h (u.pow n) (v.pow n) (v'.pow n) ih

theorem series
    {A A' B B':ℕ→ActualCountableColorPath I J Read}
    (u:∀n,ActualOldColorPathLiftIso432 (A n) (A' n))
    (v:∀n,ActualOldColorPathLiftIso432 (A n) (B n))
    (v':∀n,ActualOldColorPathLiftIso432 (A' n) (B' n))
    (h:∀n,ActualEnvelopeReplayJan02 (u n) (v n) (v' n))
    (x y c:ℕ→ℂ):
    ActualEnvelopeReplayJan02
      (ActualOldColorPathLiftIso432.series u x y)
      (ActualOldColorPathLiftIso432.series v x c)
      (ActualOldColorPathLiftIso432.series v' y c):=by
  intro i j p
  rcases p with ⟨n,p⟩
  exact congrArg (fun z=>c n • z) (h n i j p)

section Spin
open Step17Source.Occupied.HardTwo
variable {N:ℕ+}
variable {A A' B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
variable (u:ActualOldColorPathLiftIso432 A A')
variable (v:ActualOldColorPathLiftIso432 A B)(v':ActualOldColorPathLiftIso432 A' B')
variable (h:ActualEnvelopeReplayJan02 u v v')

theorem spinSpatial (g:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualEnvelopeReplayJan02 (u.spinSpatial g t)
      (actualColorSpinSpatialLiftIsoJan02 v g t)
      (actualColorSpinSpatialLiftIsoJan02 v' g t):=by
  intro i j p
  rcases p with ⟨s,w,p⟩
  simp only [actualStationarySpinSpatialPush,ActualOldColorPathLiftIso432.spinSpatial,
    actualColorSpinSpatialLiftIsoJan02,Equiv.sigmaCongrRight_apply]
  rw [h _ _ p]

theorem spinReality:
    ActualEnvelopeReplayJan02 u.spinRealityImage
      (actualColorSpinRealityLiftIsoJan02 v)
      (actualColorSpinRealityLiftIsoJan02 v'):=by
  intro i j p
  rcases p with ⟨s,w,p⟩
  simp only [actualStationarySpinRealityImage,ActualOldColorPathLiftIso432.spinRealityImage,
    actualColorSpinRealityLiftIsoJan02,Equiv.sigmaCongrRight_apply]
  rw [h _ _ p]

theorem spinRealityAverage:
    ActualEnvelopeReplayJan02 u.spinRealityAverage
      (actualColorSpinRealityAverageLiftIsoJan02 v)
      (actualColorSpinRealityAverageLiftIsoJan02 v'):=
  scale _ _ _ (add u v v' h u.spinRealityImage
    (actualColorSpinRealityLiftIsoJan02 v) (actualColorSpinRealityLiftIsoJan02 v')
    (spinReality u v v' h)) _ _ _

end Spin
end ActualEnvelopeReplayJan02

/-- The actual projected block price is a sum of its nine
positive entry magnitudes on the original matched label. -/
theorem actualEnvelopeBlockPriceReplayJan02
    {A A' B B':ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A A')
    (v:ActualOldColorPathLiftIso432 A B)(v':ActualOldColorPathLiftIso432 A' B')
    (h:ActualEnvelopeReplayJan02 u v v')
    (p:ActualEntryDominatesJan02 v)(p':ActualEntryDominatesJan02 v'):
    ActualColorLabelMajorantJan02.PriceAgree u
      (actualColorEnvelopeEntryMajorantJan02 A B v.shape p)
      (actualColorEnvelopeEntryMajorantJan02 A' B' v'.shape p'):=by
  intro i j x
  unfold actualColorEnvelopeEntryMajorantJan02
  rw [h i j x]

end
end Step17Source.Occupied.Marked
