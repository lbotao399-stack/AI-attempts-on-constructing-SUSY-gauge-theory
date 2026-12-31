import ActualHalfDisjoinedCoreMotion432

/-! One SAME completed broad OS carrier and its concrete heat/spatial
motions. The algebraic carrier is literally the dense range of read;
no surrogate pre-Hilbert model, timed-only density, cone or fields. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter TargetReconstruction.Periodic
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate BigOperators
noncomputable section
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem actualHalfCompletedMotions
    (o : Ops V) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ) (W : Word V→ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (read : (HalfDisjoinedWord (V:=V)→₀ℂ)→ₗ[ℂ] H)
    (dense : DenseRange read)
    (gram : ∀ u v : HalfDisjoinedWord (V:=V),
      ⟪read (.single u 1),read (.single v 1)⟫_ℂ=
        W (actualHalfReflect o u.val++v.val))
    (long : ∀ u w,HalfDisjoined u→HalfDisjoined w→∃ C : ℝ,∀ t : ℝ≥0,
      ‖W (actualHalfReflect o u++Point.move (actualEarlierVector t) w)‖≤C)
    (tdiag : ∀ w,HalfDisjoined w→Tendsto
      (fun t : ℝ≥0=>W (actualHalfReflect o (Point.move (actualEarlierVector t) w)++
          Point.move (actualEarlierVector t) w)) (𝓝 0) (𝓝 (W (actualHalfReflect o w++w))))
    (tcross : ∀ w,HalfDisjoined w→Tendsto
      (fun t : ℝ≥0=>W (actualHalfReflect o (Point.move (actualEarlierVector t) w)++w))
        (𝓝 0) (𝓝 (W (actualHalfReflect o w++w))))
    (sdiag : ∀ w,HalfDisjoined w→Tendsto
      (fun a : actualSpatialSub=>W (actualHalfReflect o (Point.move a.val w)++
          Point.move a.val w)) (𝓝 0) (𝓝 (W (actualHalfReflect o w++w))))
    (scross : ∀ w,HalfDisjoined w→Tendsto
      (fun a : actualSpatialSub=>W (actualHalfReflect o (Point.move a.val w)++w))
        (𝓝 0) (𝓝 (W (actualHalfReflect o w++w)))) :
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
  obtain ⟨vec,hGram,span,bind⟩ := actualHalfReadRangeCarrier W (actualHalfReflect o) read gram
  let inc : LinearMap.range read→ₗ[ℂ] H := (LinearMap.range read).subtype
  have denseInc : DenseRange inc := dense.mono (by
    rintro _ ⟨x,rfl⟩
    exact ⟨read.rangeRestrict x,rfl⟩)
  have hiso (x : LinearMap.range read) : ‖inc x‖=‖x‖ := rfl
  obtain ⟨T0,hT,hsym,ht0,htadd,hcontract,htcont⟩ :=
    actualHalfHeatCore o d S W p lim vec hGram span long tdiag tcross
  obtain ⟨U0,hU,huadj,hu0,huadd,hnorm,hucont⟩ :=
    actualHalfSpatialCore o d S W p lim vec hGram span sdiag scross
  obtain ⟨T,ht,htc,htstrong⟩ := actualCompleteStrongMotion inc denseInc hiso T0 (𝓝 0)
    hcontract htcont
  obtain ⟨U,hu,huc,hustrong⟩ := actualCompleteStrongMotion inc denseInc hiso U0 (𝓝 0)
    (fun a x=>(hnorm a x).le) hucont
  obtain ⟨htz,hta⟩ := actualCompleteMotionLaw inc denseInc T0 T ht0 htadd ht
  obtain ⟨huz,hua⟩ := actualCompleteMotionLaw inc denseInc U0 U hu0 huadd hu
  have hs (t : ℝ≥0) (x y : H) : ⟪T t x,y⟫_ℂ=⟪x,T t y⟫_ℂ := by
    have hbase (x0 y0 : LinearMap.range read) :
        ⟪T t (inc x0),inc y0⟫_ℂ=⟪inc x0,T t (inc y0)⟫_ℂ := by
      rw [ht,ht]
      exact hsym t x0 y0
    have hleft (x0 : LinearMap.range read) (y : H) :
        ⟪T t (inc x0),y⟫_ℂ=⟪inc x0,T t y⟫_ℂ := by
      have h : (fun y : H=>⟪T t (inc x0),y⟫_ℂ)=
          (fun y : H=>⟪inc x0,T t y⟫_ℂ) :=
        denseInc.equalizer (continuous_const.inner continuous_id)
          (continuous_const.inner (T t).continuous) (funext (hbase x0))
      exact congrFun h y
    have h : (fun x : H=>⟪T t x,y⟫_ℂ)=(fun x : H=>⟪x,T t y⟫_ℂ) :=
      denseInc.equalizer ((T t).continuous.inner continuous_const)
        (continuous_id.inner continuous_const) (funext fun x0=>hleft x0 y)
    exact congrFun h x
  refine ⟨T,U,?_,?_,htz,hta,htc,hs,?_,huz,hua,?_,?_,htstrong,hustrong⟩
  · intro t w
    rw [←bind w,←bind ⟨Point.move (actualEarlierVector t) w.val,
      actualHalfMove _ (actualEarlierVectorHalf t) w.2⟩]
    change T t (inc (vec w.val))=inc (vec (Point.move (actualEarlierVector t) w.val))
    rw [ht,hT _ _ w.2]
  · intro a w
    rw [←bind w,←bind ⟨Point.move a.val w.val,actualHalfMove _ (le_of_eq a.2) w.2⟩]
    change U a (inc (vec w.val))=inc (vec (Point.move a.val w.val))
    rw [hu,hU _ _ w.2]
  · intro t ψ
    have h : t=t/2+t/2 := by ring
    rw [h,hta,ContinuousLinearMap.mul_apply,←hs]
    exact inner_self_nonneg
  · intro a ψ
    have hinv : U (-a) (U a ψ)=ψ := by
      change (U (-a)*U a) ψ=ψ
      rw [←hua,neg_add_cancel,huz]
      rfl
    exact le_antisymm (huc a ψ) (by
      have h:=huc (-a) (U a ψ)
      rw [hinv] at h
      exact h)
  · exact actualCompleteMixedMotion inc denseInc T0 U0 T U ht hu
      (actualHalfCoreMotionCommute vec T0 U0 hT hU span)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualHalfCompletedMotions
