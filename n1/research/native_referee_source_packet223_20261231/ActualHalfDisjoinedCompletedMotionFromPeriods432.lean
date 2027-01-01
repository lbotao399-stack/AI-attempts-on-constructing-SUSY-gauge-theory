import ActualHalfDisjoinedWordMotionContinuity432

/-! One SAME completed broad OS carrier and its concrete heat/spatial
motions. The algebraic carrier is literally the dense range of read;
no surrogate pre-Hilbert model, timed-only density, cone or fields. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter TargetReconstruction.Periodic
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate BigOperators
noncomputable section
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actualHalfCompletedMotionsFromPeriods
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (dense : DenseRange read)
    (gram : ∀ u v : HalfDisjoinedWord (V:=V),
      ⟪read (.single u 1),read (.single v 1)⟫_ℂ=
        W (actualHalfReflect o u.val++v.val)) :
    ∃ (T : ℝ≥0→H→L[ℂ] H) (U : actualSpatialSub→H→L[ℂ] H),
      (∀ (t : ℝ≥0) (w : HalfDisjoinedWord (V:=V)),
        T t (read (.single w 1))=
          read (.single ⟨Point.move (actualEarlierVector t) w.val,
            actualHalfMove _ (actualEarlierVectorHalf t) w.2⟩ 1)) ∧
      (∀ (a : actualSpatialSub) (w : HalfDisjoinedWord (V:=V)),
        U a (read (.single w 1))=
          read (.single ⟨Point.move a.val w.val,actualHalfMove _ (le_of_eq a.2) w.2⟩ 1)) ∧
      T 0=1 ∧ (∀ s t,T (s+t)=T s*T t) ∧
      (∀ t ψ,‖T t ψ‖≤‖ψ‖) ∧
      (∀ t x y,⟪T t x,y⟫_ℂ=⟪x,T t y⟫_ℂ) ∧
      (∀ t ψ,0≤(⟪ψ,T t ψ⟫_ℂ).re) ∧
      U 0=1 ∧ (∀ a b,U (a+b)=U a*U b) ∧
      (∀ a ψ,‖U a ψ‖=‖ψ‖) ∧
      (∀ t a,T t*U a=U a*T t) ∧
      (∀ ψ,Tendsto (fun t=>T t ψ) (𝓝 0) (𝓝 ψ)) ∧
      (∀ ψ,Tendsto (fun a=>U a ψ) (𝓝 0) (𝓝 ψ)) := by
  have long (u w : Word V) (hu : HalfDisjoined u) (hw : HalfDisjoined w) :=
    TargetReconstruction.Periodic.Chain.Broad.boundedBroadFromPeriods o d S W p lim u w hu hw
  have time (w : Word V) (hw : HalfDisjoined w) :=
    actualHalfCompactMotionTendsto o d S W p lim w hw actualEarlierVector
      (𝓝 0) actualEarlierVectorTendsto
  have spatial (w : Word V) (hw : HalfDisjoined w) :=
    actualHalfCompactMotionTendsto o d S W p lim w hw
      (fun a : actualSpatialSub=>a.val) (𝓝 0) actualSpatialVectorTendsto
  exact actualHalfCompletedMotions o d S W p lim read dense gram long
    (fun w hw=>(time w hw).1) (fun w hw=>(time w hw).2)
    (fun w hw=>(spatial w hw).1) (fun w hw=>(spatial w hw).2)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfCompletedMotionsFromPeriods
