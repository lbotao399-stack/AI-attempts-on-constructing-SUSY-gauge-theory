import ActualHalfDisjoinedMotionBinding432
import ActualHalfDisjoinedSpatial432
import ActualPrePointCompleteMotion432

/-! Exact heat and spatial motions on the broad algebraic core
of the selected physical W. Concrete Point.move, not separately
chosen shift operators. Only actual long-pair and compact-profile
continuity estimates are source operands. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter TargetReconstruction.Periodic
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate BigOperators
noncomputable section
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def actualEarlierVector (t : ℝ≥0) : Space := -(t:ℝ) • e₃

theorem actualEarlierVectorHalf (t : ℝ≥0) : actualEarlierVector t 3≤0 := by
  simp [actualEarlierVector,e₃]

theorem actualEarlierVectorAdd (s t : ℝ≥0) :
    actualEarlierVector (s+t)=actualEarlierVector s+actualEarlierVector t := by
  ext μ
  simp [actualEarlierVector]
  <;> ring

theorem actualEarlierVectorMirror (t : ℝ≥0) :
    -(mirror 3 (actualEarlierVector t))=actualEarlierVector t := by
  ext μ
  fin_cases μ <;> simp [actualEarlierVector,mirror_apply,e₃]

def actualSpatialSub : AddSubgroup Space where
  carrier := {a | a 3=0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change a 3+b 3=0; rw [ha,hb]; norm_num
  neg_mem' := by intro a ha; change -(a 3)=0; rw [ha,neg_zero]

theorem actualSpatialMirror (a : actualSpatialSub) : mirror 3 a.val=a.val := by
  ext μ
  by_cases h : μ=3
  · subst μ
    have hz : a.val 3=0 := a.2
    simp [mirror_apply,hz]
  · simp [mirror_apply,h]

theorem actualHalfHeatCore
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (vec : Word V→H)
    (hGram : ∀ u w,HalfDisjoined u→HalfDisjoined w→
      ⟪vec u,vec w⟫_ℂ=W (actualHalfReflect o u++w))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=V)=>vec w.val)))
    (long : ∀ u w,HalfDisjoined u→HalfDisjoined w→∃ C : ℝ,∀ t : ℝ≥0,
      ‖W (actualHalfReflect o u++Point.move (actualEarlierVector t) w)‖≤C)
    (diag : ∀ w,HalfDisjoined w→Tendsto
      (fun t : ℝ≥0=>W (actualHalfReflect o (Point.move (actualEarlierVector t) w)++
          Point.move (actualEarlierVector t) w)) (𝓝 0) (𝓝 (W (actualHalfReflect o w++w))))
    (cross : ∀ w,HalfDisjoined w→Tendsto
      (fun t : ℝ≥0=>W (actualHalfReflect o (Point.move (actualEarlierVector t) w)++w))
        (𝓝 0) (𝓝 (W (actualHalfReflect o w++w)))) :
    ∃ T : ℝ≥0→H→ₗ[ℂ] H,
      (∀ t w,HalfDisjoined w→T t (vec w)=vec (Point.move (actualEarlierVector t) w)) ∧
      (∀ t x y,⟪T t x,y⟫_ℂ=⟪x,T t y⟫_ℂ) ∧
      T 0=1 ∧ (∀ s t,T (s+t)=T s*T t) ∧
      (∀ t x,‖T t x‖≤‖x‖) ∧
      (∀ x,Tendsto (fun t=>T t x) (𝓝 0) (𝓝 x)) := by
  let shift : ℝ≥0→Word V→Word V := fun t=>Point.move (actualEarlierVector t)
  have hshift (t : ℝ≥0) (w : Word V) (hw : HalfDisjoined w) :
      HalfDisjoined (shift t w) := actualHalfMove _ (actualEarlierVectorHalf t) hw
  have h0 (w : Word V) : shift 0 w=w := by
    simp [shift,actualEarlierVector,actualMoveZero]
  have hAdd (s t : ℝ≥0) (w : Word V) : shift (s+t) w=shift s (shift t w) := by
    simp only [shift,actualEarlierVectorAdd,actualMoveAdd]
  have hs (t : ℝ≥0) (u w : Word V) (hu : HalfDisjoined u) (hw : HalfDisjoined w) :
      W (actualHalfReflect o (shift t u)++w)=W (actualHalfReflect o u++shift t w) := by
    exact actualEarlierVectorMirror t ▸ actualHalfMoveAdjoint o d S W p lim
      (actualEarlierVector t) (actualEarlierVectorHalf t) hu hw
  obtain ⟨T,hT,hsym,hzero,hadd⟩ :=
    actualShiftSemigroup W vec shift (actualHalfReflect o) HalfDisjoined hshift h0 hAdd hGram hs span
  have hb := actualShiftLongBoundFromWordPairs W vec shift (actualHalfReflect o)
    HalfDisjoined T hshift hT hGram (actualFiniteHalfDisjoinedRepresentation vec span) long
  exact ⟨T,hT,hsym,hzero,hadd,actualShiftContraction T hzero hadd hsym hb,
    actualHalfShiftCoreTendsto W vec (actualHalfReflect o) shift T (𝓝 0)
      hGram hshift hT span diag cross⟩

theorem actualHalfSpatialCore
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (vec : Word V→H)
    (hGram : ∀ u w,HalfDisjoined u→HalfDisjoined w→
      ⟪vec u,vec w⟫_ℂ=W (actualHalfReflect o u++w))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=V)=>vec w.val)))
    (diag : ∀ w,HalfDisjoined w→Tendsto
      (fun a : actualSpatialSub=>W (actualHalfReflect o (Point.move a.val w)++
          Point.move a.val w)) (𝓝 0) (𝓝 (W (actualHalfReflect o w++w))))
    (cross : ∀ w,HalfDisjoined w→Tendsto
      (fun a : actualSpatialSub=>W (actualHalfReflect o (Point.move a.val w)++w))
        (𝓝 0) (𝓝 (W (actualHalfReflect o w++w)))) :
    ∃ U : actualSpatialSub→H→ₗ[ℂ] H,
      (∀ a w,HalfDisjoined w→U a (vec w)=vec (Point.move a.val w)) ∧
      (∀ a x y,⟪U a x,y⟫_ℂ=⟪x,U (-a) y⟫_ℂ) ∧
      U 0=1 ∧ (∀ a b,U (a+b)=U a*U b) ∧
      (∀ a x,‖U a x‖=‖x‖) ∧
      (∀ x,Tendsto (fun a=>U a x) (𝓝 0) (𝓝 x)) := by
  let shift : actualSpatialSub→Word V→Word V := fun a=>Point.move a.val
  have hshift (a : actualSpatialSub) (w : Word V) (hw : HalfDisjoined w) :
      HalfDisjoined (shift a w) := actualHalfMove _ (le_of_eq a.2) hw
  have hs (a : actualSpatialSub) (u w : Word V) (hu : HalfDisjoined u) (hw : HalfDisjoined w) :
      W (actualHalfReflect o (shift a u)++w)=W (actualHalfReflect o u++shift (-a) w) := by
    have h := actualHalfMoveAdjoint o d S W p lim a.val (le_of_eq a.2) hu hw
    rw [actualSpatialMirror] at h
    exact h
  obtain ⟨U,hU,hadj,h0,hadd,hnorm⟩ := actualHalfSpatialGroup W vec (actualHalfReflect o)
    shift hshift (fun w=>actualMoveZero w) (fun a b w=>actualMoveAdd a.val b.val w)
    hGram hs span
  exact ⟨U,hU,hadj,h0,hadd,hnorm,
    actualHalfShiftCoreTendsto W vec (actualHalfReflect o) shift U (𝓝 0)
      hGram hshift hU span diag cross⟩

/-- The two concrete physical motions commute on the same broad
algebraic word carrier. No joint spectral measure assumed. -/
theorem actualHalfCoreMotionCommute
    (vec : Word V→H)
    (T : ℝ≥0→H→ₗ[ℂ] H) (U : actualSpatialSub→H→ₗ[ℂ] H)
    (hT : ∀ t w,HalfDisjoined w→T t (vec w)=vec (Point.move (actualEarlierVector t) w))
    (hU : ∀ a w,HalfDisjoined w→U a (vec w)=vec (Point.move a.val w))
    (span : Function.Surjective
      (Finsupp.linearCombination ℂ (fun w : HalfDisjoinedWord (V:=V)=>vec w.val))) :
    ∀ t a,T t*U a=U a*T t := by
  intro t a
  ext ψ
  obtain ⟨m,c,w,hw,rfl⟩ := actualFiniteHalfDisjoinedRepresentation vec span ψ
  simp only [LinearMap.mul_apply,map_sum,map_smul]
  refine Finset.sum_congr rfl fun i _=>congrArg (fun y=>c i•y) ?_
  rw [hU _ _ (hw i),hT _ _ (actualHalfMove _ (le_of_eq a.2) (hw i)),
    hT _ _ (hw i),hU _ _ (actualHalfMove _ (actualEarlierVectorHalf t) (hw i))]
  simp only [←actualMoveAdd]
  rw [add_comm (actualEarlierVector t) a.val]

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfHeatCore
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfSpatialCore
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfCoreMotionCommute
