import ActualCorrectedIntrinsicRegionFiniteKeepJan02
import ActualOldHistorySymmetricPhysicalBandLiftIso432

/-! Exact finite keep transport through the ORIGINAL
recursive lifted path shape iso. Only membership of finite
structural labels, not equality of numerical coefficients
or weight/field values. Used to include actual filtered
local region paths in the full finite static grammar. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
noncomputable section
variable {I J K Read:Type}
variable {A B:ActualCountableColorPath I J Read}

def actualIntrinsicKeepInJan02(u:ActualOldColorPathLiftIso432 A B)
    (p:ActualIntrinsicPathKeepJan02 A)(q:ActualIntrinsicPathKeepJan02 B):Prop:=
  ∀i j x,x∈p i j→u.shape i j x∈q i j

namespace ActualIntrinsicKeepInJan02
theorem refl(p:ActualIntrinsicPathKeepJan02 A):
    actualIntrinsicKeepInJan02 (ActualOldColorPathLiftIso432.refl A) p p:=by
  intro i j x hx
  exact hx

theorem restrict(u:ActualOldColorPathLiftIso432 A B)
    (p p0:ActualIntrinsicPathKeepJan02 A)(q:ActualIntrinsicPathKeepJan02 B)
    (h:actualIntrinsicKeepInJan02 u p q)(h0:∀i j,p0 i j⊆p i j):
    actualIntrinsicKeepInJan02 u p0 q:=by
  intro i j x hx
  exact h i j x (h0 i j hx)

theorem lengthCut(u:ActualOldColorPathLiftIso432 A B)
    (p:ActualIntrinsicPathKeepJan02 A)(q:ActualIntrinsicPathKeepJan02 B)
    (a:ℝ)(R:ℕ)(h:actualIntrinsicKeepInJan02 u p q):
    actualIntrinsicKeepInJan02 u (ActualIntrinsicPathKeepJan02.lengthCut p a R) q:=by
  intro i j x hx
  exact h i j x (Finset.mem_filter.mp hx).1

theorem scale(u:ActualOldColorPathLiftIso432 A B)
    (p:ActualIntrinsicPathKeepJan02 A)(q:ActualIntrinsicPathKeepJan02 B)
    (a b:ℂ)(h:actualIntrinsicKeepInJan02 u p q):
    actualIntrinsicKeepInJan02 (u.scale a b)
      (ActualIntrinsicPathKeepJan02.scale p a)(ActualIntrinsicPathKeepJan02.scale q b):=h

theorem adj(u:ActualOldColorPathLiftIso432 A B)
    (p:ActualIntrinsicPathKeepJan02 A)(q:ActualIntrinsicPathKeepJan02 B)
    (h:actualIntrinsicKeepInJan02 u p q):
    actualIntrinsicKeepInJan02 u.adj (ActualIntrinsicPathKeepJan02.adj p)
      (ActualIntrinsicPathKeepJan02.adj q):=by
  intro i j x hx
  exact h j i x hx

theorem add{A' B':ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 A B)(v:ActualOldColorPathLiftIso432 A' B')
    (p:ActualIntrinsicPathKeepJan02 A)(q:ActualIntrinsicPathKeepJan02 B)
    (p':ActualIntrinsicPathKeepJan02 A')(q':ActualIntrinsicPathKeepJan02 B')
    (h:actualIntrinsicKeepInJan02 u p q)(h':actualIntrinsicKeepInJan02 v p' q'):
    actualIntrinsicKeepInJan02 (u.add v) (ActualIntrinsicPathKeepJan02.add p p')
      (ActualIntrinsicPathKeepJan02.add q q'):=by
  classical
  intro i j x hx
  cases x with
  | inl x=>
    simpa [ActualIntrinsicPathKeepJan02.add,ActualOldColorPathLiftIso432.add] using
      h i j x (by simpa [ActualIntrinsicPathKeepJan02.add] using hx)
  | inr x=>
    simpa [ActualIntrinsicPathKeepJan02.add,ActualOldColorPathLiftIso432.add] using
      h' i j x (by simpa [ActualIntrinsicPathKeepJan02.add] using hx)

theorem mul [Fintype J]{A' B':ActualCountableColorPath J K Read}
    (u:ActualOldColorPathLiftIso432 A B)(v:ActualOldColorPathLiftIso432 A' B')
    (p:ActualIntrinsicPathKeepJan02 A)(q:ActualIntrinsicPathKeepJan02 B)
    (p':ActualIntrinsicPathKeepJan02 A')(q':ActualIntrinsicPathKeepJan02 B')
    (h:actualIntrinsicKeepInJan02 u p q)(h':actualIntrinsicKeepInJan02 v p' q'):
    actualIntrinsicKeepInJan02 (u.mul v) (ActualIntrinsicPathKeepJan02.mul p p')
      (ActualIntrinsicPathKeepJan02.mul q q'):=by
  classical
  intro i k x hx
  rcases x with ⟨j,a,b⟩
  simp only [ActualIntrinsicPathKeepJan02.mul,Finset.mem_sigma,Finset.mem_univ,true_and,
    Finset.mem_product,ActualOldColorPathLiftIso432.mul,
    Equiv.sigmaCongrRight_apply,Equiv.prodCongr_apply] at hx ⊢
  exact ⟨h i j a hx.1,h' j k b hx.2⟩

theorem pow [Fintype I][DecidableEq I]{A B:ActualCountableColorPath I I Read}
    (u:ActualOldColorPathLiftIso432 A B)
    (p:ActualIntrinsicPathKeepJan02 A)(q:ActualIntrinsicPathKeepJan02 B)
    (h:actualIntrinsicKeepInJan02 u p q)(n:ℕ):
    actualIntrinsicKeepInJan02 (u.pow n) (ActualIntrinsicPathKeepJan02.pow p n)
      (ActualIntrinsicPathKeepJan02.pow q n):=by
  induction n with
  | zero=>exact refl _
  | succ n ih=>exact mul u (u.pow n) p q _ _ h ih

theorem series {A B:ℕ→ActualCountableColorPath I J Read}
    (u:∀k,ActualOldColorPathLiftIso432 (A k) (B k))
    (p:∀k,ActualIntrinsicPathKeepJan02 (A k))(q:∀k,ActualIntrinsicPathKeepJan02 (B k))
    (a b:ℕ→ℂ)(d:ℕ)(h:∀k,actualIntrinsicKeepInJan02 (u k) (p k) (q k)):
    actualIntrinsicKeepInJan02 (ActualOldColorPathLiftIso432.series u a b)
      (ActualIntrinsicPathKeepJan02.series p a d)(ActualIntrinsicPathKeepJan02.series q b d):=by
  classical
  intro i j x hx
  rcases x with ⟨k,x⟩
  simp only [ActualIntrinsicPathKeepJan02.series,Finset.mem_sigma,
    ActualOldColorPathLiftIso432.series,Equiv.sigmaCongrRight_apply] at hx ⊢
  exact ⟨hx.1,h k i j x hx.2⟩

end ActualIntrinsicKeepInJan02

section PhysicalSign
open Step17Source.Occupied.HardTwo
variable {N:ℕ+}
variable {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}

theorem actualIntrinsicSpinRealityKeepInJan02
    (u:ActualOldColorPathLiftIso432 A B)(p:ActualIntrinsicPathKeepJan02 A)
    (q:ActualIntrinsicPathKeepJan02 B)(h:actualIntrinsicKeepInJan02 u p q):
    actualIntrinsicKeepInJan02 u.spinRealityImage
      (actualIntrinsicSpinRealityKeepJan02 p)(actualIntrinsicSpinRealityKeepJan02 q):=by
  classical
  intro i j x hx
  rcases x with ⟨s,t,x⟩
  simp only [actualIntrinsicSpinRealityKeepJan02,Finset.mem_sigma,Finset.mem_univ,
    true_and,ActualOldColorPathLiftIso432.spinRealityImage,Equiv.sigmaCongrRight_apply] at hx ⊢
  exact h (i.1,s) (j.1,t) x hx

theorem actualIntrinsicSpinSpatialKeepInJan02
    (u:ActualOldColorPathLiftIso432 A B)(p:ActualIntrinsicPathKeepJan02 A)
    (q:ActualIntrinsicPathKeepJan02 B)(h:actualIntrinsicKeepInJan02 u p q)
    (g:ActualStationaryHChannel)(t:Paper.Lattice N):
    actualIntrinsicKeepInJan02 (u.spinSpatial g t)
      (actualIntrinsicSpinSpatialKeepJan02 p g t)(actualIntrinsicSpinSpatialKeepJan02 q g t):=by
  classical
  intro i j x hx
  rcases x with ⟨s,v,x⟩
  simp only [actualIntrinsicSpinSpatialKeepJan02,Finset.mem_sigma,Finset.mem_univ,
    true_and,ActualOldColorPathLiftIso432.spinSpatial,Equiv.sigmaCongrRight_apply] at hx ⊢
  exact h _ _ x hx

variable (hs:List ActualSmoothOccupiedStep)(U V:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K a:ℝ)
variable (rU rV:(Paper.Lattice N×Fin 4)→List Read)(stride R d:ℕ)

/-- Exact original ordered Fourier/error and power/series
path labels, transported through literal original shape
isomorphism. Neither physical field is replaced in value. -/
theorem actualIntrinsicUnsymSignKeepInJan02:
    actualIntrinsicKeepInJan02 (actualOldHistoryUnsymSignIso432 hs U V cut η K a rU rV stride)
      (actualIntrinsicUnsymSignKeepJan02 hs U cut η K a rU stride R d)
      (actualIntrinsicUnsymSignKeepJan02 hs V cut η K a rV stride R d):=by
  unfold actualOldHistoryUnsymSignIso432 actualIntrinsicUnsymSignKeepJan02
  apply ActualIntrinsicKeepInJan02.mul
  · intro i j x h
    exact h
  · apply ActualIntrinsicKeepInJan02.series
    intro n
    apply ActualIntrinsicKeepInJan02.pow
    intro i j x h
    exact h

theorem actualIntrinsicAxisSignKeepInJan02:
    actualIntrinsicKeepInJan02 (actualOldHistoryAxisFullSignAverageIso432 hs U V cut η K a rU rV stride)
      (actualIntrinsicAxisSignKeepJan02 hs U cut η K a rU stride R d)
      (actualIntrinsicAxisSignKeepJan02 hs V cut η K a rV stride R d):=by
  classical
  intro i j x hx
  rcases x with ⟨g,x⟩
  simp only [actualIntrinsicAxisSignKeepJan02,Finset.mem_sigma,Finset.mem_univ,
    true_and,actualOldHistoryAxisFullSignAverageIso432,Equiv.sigmaCongrRight_apply] at hx ⊢
  have H:=actualIntrinsicUnsymSignKeepInJan02 hs
    (actualStationaryHPullField g 0 U) (actualStationaryHPullField g 0 V)
    (actualOldSignedPhysicalPulledCut432 g 0 cut) η K a
    (rU∘actualStationaryHPositiveRead g 0) (rV∘actualStationaryHPositiveRead g 0) stride R d
  have h0:=actualIntrinsicSpinSpatialKeepInJan02 _ _ _ H g 0
  exact h0 i j x hx

theorem actualIntrinsicSymmetricSignKeepInJan02:
    actualIntrinsicKeepInJan02 (actualOldHistorySymmetricFullSignIso432 hs U V cut η K a rU rV stride)
      (actualIntrinsicSymmetricSignKeepJan02 hs U cut η K a rU stride R d)
      (actualIntrinsicSymmetricSignKeepJan02 hs V cut η K a rV stride R d):=by
  unfold actualOldHistorySymmetricFullSignIso432 actualIntrinsicSymmetricSignKeepJan02
    ActualOldColorPathLiftIso432.spinRealityAverage
  have h:=actualIntrinsicAxisSignKeepInJan02 hs U V cut η K a rU rV stride R d
  have hH:=ActualIntrinsicKeepInJan02.scale _ _ _ (1/2) (1/2)
    (ActualIntrinsicKeepInJan02.add _ _ _ _ _ _ h (ActualIntrinsicKeepInJan02.adj _ _ _ h))
  exact ActualIntrinsicKeepInJan02.scale _ _ _ (1/2) (1/2)
    (ActualIntrinsicKeepInJan02.add _ _ _ _ _ _ hH
      (actualIntrinsicSpinRealityKeepInJan02 _ _ _ hH))

theorem actualIntrinsicProjectionKeepInJan02:
    actualIntrinsicKeepInJan02 (actualOldHistorySymmetricProjectionIso432 hs U V cut η K a rU rV stride)
      (ActualIntrinsicPathKeepJan02.scale
        (ActualIntrinsicPathKeepJan02.add ActualIntrinsicPathKeepJan02.one
          (actualIntrinsicSymmetricSignKeepJan02 hs U cut η K a rU stride R d)) (1/2))
      (ActualIntrinsicPathKeepJan02.scale
        (ActualIntrinsicPathKeepJan02.add ActualIntrinsicPathKeepJan02.one
          (actualIntrinsicSymmetricSignKeepJan02 hs V cut η K a rV stride R d)) (1/2)):=by
  unfold actualOldHistorySymmetricProjectionIso432
  have h:=actualIntrinsicSymmetricSignKeepInJan02 hs U V cut η K a rU rV stride R d
  exact ActualIntrinsicKeepInJan02.scale _ _ _ (1/2) (1/2)
    (ActualIntrinsicKeepInJan02.add _ _ _ _ _ _ (ActualIntrinsicKeepInJan02.refl _) h)

theorem actualIntrinsicHalfSignKeepInJan02:
    actualIntrinsicKeepInJan02 (actualOldHistorySymLiteralCumulativeSignIso432 hs U V cut η K a rU rV stride)
      (ActualIntrinsicPathKeepJan02.scale
        (actualIntrinsicSymmetricSignKeepJan02 hs U cut η K a rU stride R d) (1/2))
      (ActualIntrinsicPathKeepJan02.scale
        (actualIntrinsicSymmetricSignKeepJan02 hs V cut η K a rV stride R d) (1/2)):=by
  exact ActualIntrinsicKeepInJan02.scale _ _ _ (1/2) (1/2)
    (actualIntrinsicSymmetricSignKeepInJan02 hs U V cut η K a rU rV stride R d)

end PhysicalSign

section PhysicalGraph
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualIntrinsicStationaryCKeepInJan02
    {G G' P P':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (u:ActualOldColorPathLiftIso432 G G')(v:ActualOldColorPathLiftIso432 P P')
    (g:ActualIntrinsicPathKeepJan02 G)(g':ActualIntrinsicPathKeepJan02 G')
    (p:ActualIntrinsicPathKeepJan02 P)(p':ActualIntrinsicPathKeepJan02 P')
    (hg:actualIntrinsicKeepInJan02 u g g')(hp:actualIntrinsicKeepInJan02 v p p'):
    actualIntrinsicKeepInJan02 (u.stationaryC v)
      (actualIntrinsicStationaryCKeepJan02 G P g p)
      (actualIntrinsicStationaryCKeepJan02 G' P' g' p'):=by
  unfold actualIntrinsicStationaryCKeepJan02 ActualOldColorPathLiftIso432.stationaryC
  exact ActualIntrinsicKeepInJan02.mul _ _ _ _ _ _
    (ActualIntrinsicKeepInJan02.mul _ _ _ _ _ _
      (ActualIntrinsicKeepInJan02.add _ _ _ _ _ _ (ActualIntrinsicKeepInJan02.refl _)
        (ActualIntrinsicKeepInJan02.scale _ _ _ (-1) (-1) hp)) hg) hp

/-- Explicit incoming graph path shape has the original
finite explicit degree marks; no numeric field condition
in its finite keep, and exact original field-independent
shape iso after splitting the original prior option. -/
theorem actualIntrinsicIncomingGraphKeepInJan02(G:ExplicitGraphState N)
    (s:ActualSmoothOccupiedStep)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (rU rV:ActualStationaryLink N→List Read)(a:ℝ):
    actualIntrinsicKeepInJan02 (explicitIncomingLiftIso G s U V cut rU rV a)
      (actualIntrinsicIncomingGraphKeepJan02 G s U rU cut a)
      (actualIntrinsicIncomingGraphKeepJan02 G s V rV cut a):=by
  cases G <;> intro i j x hx <;> exact hx

end PhysicalGraph

end
end Step17Source.Occupied.Marked
