import TargetBroadMotion.ActualHalfDisjoinedArbitraryWordContinuity432
import TargetBroadMotion.ActualHalfDisjoinedCompletedMotion432

/-! The actual broad reflected diagonal/cross motion continuity
is a direct consequence of arbitrary compact word partitioning
on the SAME selected W. This supplies all four former continuity
operands of the bounded completed heat/spatial proof. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter Metric TargetReconstruction.Periodic TargetReconstruction.Periodic.Chain
open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace BigOperators
noncomputable section
variable {V α : Type} [AddCommGroup V] [Module ℂ V]

omit [AddCommGroup V] [Module ℂ V] in
/-- Literal indexed list read of two actual independently moved
words. This is pure finite geometry, no field value. -/
theorem actualIndexedMovePair (u v : Word V) (a b : Space) :
    Words.word (fun i : Fin (u++v).length=>(u++v)[i.val].1)
      (fun i=>shift (if i.val<u.length then a else b) ((u++v)[i.val].2)) =
    Point.move a u++Point.move b v := by
  classical
  apply List.ext_getElem
  · simp [Words.word,Point.move]
  · intro i hi hi'
    by_cases h : i<u.length
    · simp [Words.word,Point.move,List.getElem_append_left,h]
    · have hh : u.length ≤ i := Nat.le_of_not_gt h
      simp [Words.word,Point.move,List.getElem_append_right,hh,h]

omit [AddCommGroup V] [Module ℂ V] in
theorem actualIndexedWord (w : Word V) :
    Words.word (fun i : Fin w.length=>w[i.val].1) (fun i=>w[i.val].2)=w := by
  simp [Words.word]

omit [AddCommGroup V] [Module ℂ V] in
/-- Common positive full Euclidean pair margin, expressed on
the exact finite indexed list (both orders). -/
theorem actualIndexedPairMargin {w : Word V} (hw : Disjoined w) :
    ∃ δ>0,∀ i j : Fin w.length,i≠j→∀ x∈tsupport w[i.val].2,
      ∀ y∈tsupport w[j.val].2,δ≤dist x y := by
  obtain ⟨δ,hδ,hs⟩ := actualHalfCommonMargin hw
  refine ⟨δ,hδ,fun i j hij x hx y hy=>?_⟩
  rcases lt_or_gt_of_ne hij with h|h
  · have hsep := List.pairwise_iff_get.mp hs i j h
    simpa [dist_eq_norm] using hsep x hx y hy
  · have hsep := List.pairwise_iff_get.mp hs j i h
    rw [dist_comm]
    simpa [dist_eq_norm] using hsep y hy x hx

theorem actualMovePairTendsto
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (u v : Word V) (h : Disjoined (u++v))
    (a b : α→Space) (l : Filter α)
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun t=>W (Point.move (a t) u++Point.move (b t) v)) l (𝓝 (W (u++v))) := by
  classical
  obtain ⟨law,ℓ,hℓ,C,bound⟩ := Words.lawNode V o W d S p lim
  obtain ⟨δ,hδ,hsep⟩ := actualIndexedPairMargin h
  let w := u++v
  let k := w.length
  let vv : Fin k→V := fun i=>w[i.val].1
  let f : Fin k→Test := fun i=>w[i.val].2
  let sh (t : α) (i : Fin k) : Space := if i.val<u.length then a t else b t
  have hc (i : Fin k) : HasCompactSupport (f i) := h.1 _ (List.getElem_mem _)
  have hsh (i : Fin k) : Tendsto (fun t=>sh t i) l (𝓝 0) := by
    by_cases hi : i.val<u.length
    · simpa [sh,hi] using ha
    · simpa [sh,hi] using hb
  have H := Chain.Broad.arbitraryWordShiftTendsto hℓ hδ law C bound vv f hc hsep sh l hsh
  have hbase : Words.word vv f=u++v := actualIndexedWord _
  have hmove (t : α) : Words.word vv (fun i=>shift (sh t i) (f i))=
      Point.move (a t) u++Point.move (b t) v := actualIndexedMovePair u v (a t) (b t)
  simpa only [hbase,hmove] using H

theorem actualHalfCompactMotionTendsto
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (w : Word V) (hw : HalfDisjoined w)
    (a : α→Space) (l : Filter α) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun t=>W (actualHalfReflect o (Point.move (a t) w)++Point.move (a t) w))
      l (𝓝 (W (actualHalfReflect o w++w))) ∧
    Tendsto (fun t=>W (actualHalfReflect o (Point.move (a t) w)++w))
      l (𝓝 (W (actualHalfReflect o w++w))) := by
  have hm : Tendsto (fun t=>mirror 3 (a t)) l (𝓝 0) := by
    have h0 : mirror 3 0 = 0 := map_zero _
    rw [← h0]
    exact ((mirror 3).continuous.tendsto 0).comp ha
  have h := actualHalfReflectJoin o hw hw
  constructor
  · simpa only [actualHalfReflectMove] using
      actualMovePairTendsto o d S W p lim (actualHalfReflect o w) w h
        (fun t=>mirror 3 (a t)) a l hm ha
  · simpa only [actualHalfReflectMove,actualMoveZero] using
      actualMovePairTendsto o d S W p lim (actualHalfReflect o w) w h
        (fun t=>mirror 3 (a t)) (fun _=>0) l hm tendsto_const_nhds

theorem actualEarlierVectorTendsto :
    Tendsto actualEarlierVector (𝓝 0) (𝓝 0) := by
  have h : Continuous actualEarlierVector := by
    unfold actualEarlierVector
    fun_prop
  simpa [actualEarlierVector] using h.tendsto 0

theorem actualSpatialVectorTendsto :
    Tendsto (fun a : actualSpatialSub=>a.val) (𝓝 0) (𝓝 (0:Space)) := by
  exact continuous_subtype_val.tendsto 0

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
