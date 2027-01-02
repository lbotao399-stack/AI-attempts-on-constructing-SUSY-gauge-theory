import ActualOldNativeAffineSignedFaceEquiv432
import ActualOldNativeSignedAffineCoordinateInverse432
import OriginalActualGeneratedSeedGeometry851
/-! Actual signed anchor is a physical incident corner of its exact
registered positive face, and a physical endpoint of its exact stored
bond. Negative directions use the actual predecessor. This is geometry
only, not a statement that raw predictor recomputation is equivariant. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeAffineSignedLowerCorner432(h:H)(x:Site n)(i j:Fin 4):
    let q:=actualOldNativeAffineSignedLower432 h x i j
    actualOldNativeAffineSignedSite432 h x∈
      ({q,advance q (h.1 i),advance q (h.1 j),advance (advance q (h.1 i)) (h.1 j)}:Finset (Site n)):=by
  classical
  dsimp
  by_cases hi:h.2 i=true <;> by_cases hj:h.2 j=true
  · simp [actualOldNativeAffineSignedLower432,hi,hj]
  · have he:advance (actualOldNativeAffineSignedLower432 h x i j) (h.1 j)=actualOldNativeAffineSignedSite432 h x:=by
      simp [actualOldNativeAffineSignedLower432,hi,hj,advance_retreat]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl he.symm)))))
  · have he:advance (actualOldNativeAffineSignedLower432 h x i j) (h.1 i)=actualOldNativeAffineSignedSite432 h x:=by
      simp [actualOldNativeAffineSignedLower432,hi,hj,advance_retreat]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl he.symm)))
  · have he:advance (advance (actualOldNativeAffineSignedLower432 h x i j) (h.1 i)) (h.1 j)=
        actualOldNativeAffineSignedSite432 h x:=by
      simp only [actualOldNativeAffineSignedLower432,hi,hj,Bool.false_eq_true,if_false]
      rw [advance_retreat_comm,advance_retreat,advance_retreat]
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he.symm))))))

theorem actualOldNativeAffineRegisteredFaceCorner432(h:H)(f:RegisteredFace n):
    let q:=actualOldNativeAffineRegisteredFaceEquiv432 h f
    actualOldNativeAffineSignedSite432 h f.1∈
      ({q.1,advance q.1 (orderedFaceAxis q.2 0),advance q.1 (orderedFaceAxis q.2 1),
        advance (advance q.1 (orderedFaceAxis q.2 0)) (orderedFaceAxis q.2 1)}:Finset (Site n)):=by
  classical
  let x:=actualOldNativeAffineSignedLower432 h f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)
  let J:=actualOldNativeAffineFaceLabel432 h f.2
  let i:=h.1 (orderedFaceAxis f.2 0)
  let j:=h.1 (orderedFaceAxis f.2 1)
  change actualOldNativeAffineSignedSite432 h f.1∈
    ({x,advance x (orderedFaceAxis J 0),advance x (orderedFaceAxis J 1),
      advance (advance x (orderedFaceAxis J 0)) (orderedFaceAxis J 1)}:Finset (Site n))
  have hm:=actualOldNativeAffineSignedLowerCorner432 h f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)
  change actualOldNativeAffineSignedSite432 h f.1∈({x,advance x i,advance x j,advance (advance x i) j}:Finset (Site n)) at hm
  rcases actualOldNativeAffineFaceLabelAxes432 h f.2 with ⟨h0,h1⟩|⟨h0,h1⟩
  · rw [show orderedFaceAxis J 0=i from h0,show orderedFaceAxis J 1=j from h1]
    exact hm
  · rw [show orderedFaceAxis J 0=j from h0,show orderedFaceAxis J 1=i from h1]
    rw [advance_comm x j i]
    simpa only [Finset.mem_insert,Finset.mem_singleton,or_left_comm,or_comm,or_assoc] using hm

theorem actualOldNativeAffineSignedStoredEndpoint432(h:H)(b:Link n):
    let q:=actualOldNativeAffineSignedStoredEquiv432 h b
    actualOldNativeAffineSignedSite432 h b.1∈({q.1,advance q.1 q.2}:Finset (Site n)):=by
  classical
  change actualOldNativeAffineSignedSite432 h b.1∈
    ({(actualOldNativeAffineSignedStored432 h b).1,
      advance (actualOldNativeAffineSignedStored432 h b).1 (actualOldNativeAffineSignedStored432 h b).2}:Finset (Site n))
  by_cases hb:h.2 b.2=true <;> simp [actualOldNativeAffineSignedStored432,hb,advance_retreat]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedLowerCorner432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineRegisteredFaceCorner432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedStoredEndpoint432
