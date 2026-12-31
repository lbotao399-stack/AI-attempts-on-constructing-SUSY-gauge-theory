import TargetBroadOSCore.ActualHalfDisjoinedPeriodBinding432
import TargetReconstruction.Periodic.PointSupport

/-! Literal actual broad half-word motions for heat, spatial
translations and slab insertion. No timed order of the old
exterior word is invoked. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter TargetReconstruction.Periodic
open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace BigOperators NNReal
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def actualEarlierVector (t : ℝ≥0) : Space := -(t:ℝ) • e₃

omit [AddCommGroup V] [Module ℂ V] in
theorem actualMoveDisjoined (a : Space) {w : Word V} (h : Disjoined w) :
    Disjoined (Point.move a w) := by
  refine ⟨?_,List.pairwise_map.mpr (h.2.imp ?_)⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact WordN.compact_shift a (h.1 f hf)
  · intro e f hef
    exact Set.disjoint_left.mpr fun _ hx hy=>
      Set.disjoint_left.mp hef (Point.shift_mem hx) (Point.shift_mem hy)

omit [AddCommGroup V] [Module ℂ V] in
theorem actualHalfMove (a : Space) (ha : a 3≤0) {w : Word V}
    (h : HalfDisjoined w) : HalfDisjoined (Point.move a w) := by
  refine ⟨actualMoveDisjoined a h.1,?_⟩
  intro e he x hx
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  have ht := h.2 f hf (x-a) (Point.shift_mem hx)
  change x 3-a 3<0 at ht
  linarith

omit [AddCommGroup V] [Module ℂ V] in
/-- New local row lies in the gap between the plane and the translated
arbitrary disjoined exterior word. No restriction on the time
ordering inside the exterior word is needed. -/
theorem actualHalfAppendSlab (ε : ℝ) (hε : 0<ε)
    (e : V×Test) (hc : HasCompactSupport e.2)
    (he : ∀ x∈tsupport e.2,-ε<x 3 ∧ x 3<0) {w : Word V}
    (hw : HalfDisjoined w) :
    HalfDisjoined (e::Point.move (-ε • e₃) w) := by
  have ha : (-ε • e₃ : Space) 3≤0 := by simp [e₃]; linarith
  have hm := actualHalfMove (-ε • e₃) ha hw
  refine ⟨⟨?_,List.pairwise_cons.mpr ⟨?_,hm.1.2⟩⟩,?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact hc
    · exact hm.1.1 f hf
  · intro f hf
    refine Set.disjoint_left.2 fun x hx hy=>?_
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    have ht := hw.2 g hg (x-(-ε • e₃)) (Point.shift_mem hy)
    simp [e₃] at ht
    linarith [(he x hx).1]
  · intro f hf x hx
    rcases List.mem_cons.mp hf with rfl|hf
    · exact (he x hx).2
    · exact hm.2 f hf x hx

omit [AddCommGroup V] [Module ℂ V] in
theorem actualMoveZero (w : Word V) : Point.move 0 w=w := by
  induction w with
  | nil=>rfl
  | cons e w ih=>
    change (e.1,shift 0 e.2)::Point.move 0 w=e::w
    rw [ih]
    congr 1
    exact Prod.ext rfl (SchwartzMap.ext fun x=>by simp [shift_apply])

omit [AddCommGroup V] [Module ℂ V] in
theorem actualMoveAdd (a b : Space) (w : Word V) :
    Point.move (a+b) w=Point.move a (Point.move b w) := by
  induction w with
  | nil=>rfl
  | cons e w ih=>
    change (e.1,shift (a+b) e.2)::Point.move (a+b) w=
      (e.1,shift a (shift b e.2))::Point.move a (Point.move b w)
    rw [ih]
    congr 1
    exact Prod.ext rfl (SchwartzMap.ext fun x=>by simp [shift_apply,sub_sub])

omit [AddCommGroup V] [Module ℂ V] in
theorem actualMoveAppend (a : Space) (u w : Word V) :
    Point.move a (u++w)=Point.move a u++Point.move a w := by
  simp [Point.move,List.map_append]

theorem actualHalfReflectMove (o : Ops V) (a : Space) (w : Word V) :
    actualHalfReflect o (Point.move a w)=Point.move (mirror 3 a) (actualHalfReflect o w) := by
  unfold actualHalfReflect Point.move
  rw [←List.map_reverse,List.map_map,List.map_map]
  apply List.map_congr_left
  intro e he
  refine Prod.ext rfl (SchwartzMap.ext fun x=>?_ )
  simp [mirrorT_apply,shift_apply, map_sub,WordN.mirror_inv]

omit [AddCommGroup V] [Module ℂ V] in
/-- Eventual period separation for every disjoint compact word,
including the cross-half reflected word. -/
theorem actualEventuallySeparate {d : ℕ→ℝ}
    (hd : Tendsto d atTop atTop) {w : Word V} (h : Disjoined w) :
    ∀ᶠ i in atTop,Separate (d i) w := by
  obtain ⟨δ,hδ,hs⟩ := actualHalfCommonMargin h
  have hi : ∀ᶠ i in atTop,∀ e∈w,∀ x∈tsupport e.2,∀ μ,|x μ|≤d i/2-δ := by
    refine (eventually_all_finite w.finite_toSet).mpr fun e he=>?_
    obtain ⟨C,hC⟩ := (h.1 e he).isCompact.isBounded.exists_norm_le
    filter_upwards [hd.eventually (eventually_ge_atTop (2*(C+δ)))] with i hi x hx μ
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x μ).trans ((hC x hx).trans (by linarith))
  exact hi.mono fun _ hbox=>WordN.sep hδ ⟨hbox,hs⟩

theorem actualMoveInvariant
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (a : Space) {w : Word V} (h : Disjoined w) : W (Point.move a w)=W w := by
  refine tendsto_nhds_unique_of_eventuallyEq (lim _ (actualMoveDisjoined a h)) (lim _ h) ?_
  filter_upwards [actualEventuallySeparate p.periods h] with i hi
  exact p.translation i a w _ hi (Point.moved a w)

/-- Actual same-law reflected adjoint movement. If a is spatial,
mirror a=a so the adjoint is the opposite shift; if a is earlier
pure time, mirror a=-a so the shift is symmetric. -/
theorem actualHalfMoveAdjoint
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (a : Space) (ha : a 3≤0) {u w : Word V}
    (hu : HalfDisjoined u) (hw : HalfDisjoined w) :
    W (actualHalfReflect o (Point.move a u)++w)=
      W (actualHalfReflect o u++Point.move (-(mirror 3 a)) w) := by
  have h := actualMoveInvariant o d S W p lim (-(mirror 3 a))
    (actualHalfReflectJoin o (actualHalfMove a ha hu) hw)
  rw [actualMoveAppend,actualHalfReflectMove,←actualMoveAdd,neg_add_cancel,actualMoveZero] at h
  rw [actualHalfReflectMove]
  exact h.symm

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
