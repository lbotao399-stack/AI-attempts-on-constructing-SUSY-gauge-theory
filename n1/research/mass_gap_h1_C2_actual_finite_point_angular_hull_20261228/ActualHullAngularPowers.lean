import XuGap.ActualAllAxisPointPowers
import XuGap.ActualHullFieldLinearity
import XuGap.ActualAngularEventual
noncomputable section
open MeasureTheory Filter Topology Real Set Metric
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (K:ActualOperators8Labels X.fields) {m n:ℕ}
 (label:SpinSlots m n→ι)
 (hAdd:∀ v w (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
   (X.fields.smear (label (v+w)) f).act=(X.fields.smear (label v) f).act+(X.fields.smear (label w) f).act)
 (hSmul:∀ c:ℂ,∀ v:SpinSlots m n,∀ f:SpaceTest,HasCompactSupport (⇑f:Momentum→ℂ)→
   (X.fields.smear (label (c • v)) f).act=c • (X.fields.smear (label v) f).act)
 (j:ℝ)
 (χ:CompactTransfer) (ho:0∉tsupport χ.f)
 {R:ℝ} (hR:0<R) (hRadius:tsupport χ.f⊆closedBall (0:Momentum) R)
include hAdd hSmul ho hR hRadius K in
theorem actualHull_refinedEven6 (hWeight:∀ z:ℂ,ActualRotatedEvenWeight X K (label (extremal m n z)) j z)
    (v:SpinSlots m n):
    ∃ C:ℝ,0≤C∧∀ s L₀:ℝ,0<s→0<L₀→
      ∀ᶠ E:ℝ in 𝓝[>] 0,‖shellRead χ.test (E*s) (S.moving (physicalPoint (X.fields.form (label v)) (E*L₀) 0) (E*L₀) 1)‖≤
        C*(E^(j+1)*√L₀*s^(j+1/2)):=by
  let A (E s L₀:ℝ):SpinSlots m n→ₗ[ℂ](Momentum→H→L[ℂ] H):=actualHullMoving X label hAdd hSmul (E*L₀)
  have ha:∀ E s L₀:ℝ,0<E→0<s→0<L₀→∀ w,RegularBand (A E s L₀ w):=by
    intro E s L₀ hE hs hL w
    unfold A
    rw [actualHullMoving_eq]
    exact S.moving_regular _ (mul_nonneg hE.le hL.le) 1
  have hExt (g:CompactTransfer) (hg:tsupport g.f⊆tsupport χ.f) (z:ℂ)
      (hn:∀ k∈tsupport g.f,⟪k,nullChart z⟫_ℝ≠0):
      ∃ C:ℝ,0≤C∧∀ s L₀:ℝ,0<s→0<L₀→
        ∀ᶠ E:ℝ in 𝓝[>] 0,‖shellRead g.test (E*s) (A E s L₀ (extremal m n z))‖≤C*(E^(j+1)*√L₀*s^(j+1/2)):=by
    have hRad (k:Momentum) (hk:g.test k≠0):‖k‖≤R:=by
      have hp:=hRadius (hg (subset_closure hk))
      simpa only [Metric.mem_closedBall,dist_zero_right] using hp
    obtain ⟨C,hC,h⟩:=actualAllAxisEven_refined6 X K _ j z (hWeight z) hR g hn hRad
    refine ⟨C,hC,fun s L₀ hs hL=>?_⟩
    simp_rw [A,actualHullMoving_eq]
    exact h s L₀ hs hL
  obtain ⟨C,hC,h⟩:=actualAngular_eventual A ha (fun E s L₀=>E^(j+1)*√L₀*s^(j+1/2)) χ ho hExt v
  refine ⟨C,hC,fun s L₀ hs hL=>?_⟩
  have hh:=h s L₀ hs hL
  simp_rw [A,actualHullMoving_eq] at hh
  exact hh
include hAdd hSmul ho hR hRadius K in
theorem actualHull_refinedOdd5 (hWeight:∀ z:ℂ,ActualRotatedOddWeight X (label (extremal m n z)) j z)
    (v:SpinSlots m n):
    ∃ C:ℝ,0≤C∧∀ s L₀:ℝ,0<s→0<L₀→
      ∀ᶠ E:ℝ in 𝓝[>] 0,‖shellRead χ.test (E*s) (S.moving (physicalPoint (X.fields.form (label v)) (E*L₀) 0) (E*L₀) 1)‖≤
        C*(E*s)^(j+1):=by
  let A (E s L₀:ℝ):SpinSlots m n→ₗ[ℂ](Momentum→H→L[ℂ] H):=actualHullMoving X label hAdd hSmul (E*L₀)
  have ha:∀ E s L₀:ℝ,0<E→0<s→0<L₀→∀ w,RegularBand (A E s L₀ w):=by
    intro E s L₀ hE hs hL w
    unfold A
    rw [actualHullMoving_eq]
    exact S.moving_regular _ (mul_nonneg hE.le hL.le) 1
  have hExt (g:CompactTransfer) (hg:tsupport g.f⊆tsupport χ.f) (z:ℂ)
      (_hn:∀ k∈tsupport g.f,⟪k,nullChart z⟫_ℝ≠0):
      ∃ C:ℝ,0≤C∧∀ s L₀:ℝ,0<s→0<L₀→
        ∀ᶠ E:ℝ in 𝓝[>] 0,‖shellRead g.test (E*s) (A E s L₀ (extremal m n z))‖≤C*(E*s)^(j+1):=by
    have hRad (k:Momentum) (hk:g.test k≠0):‖k‖≤R:=by
      have hp:=hRadius (hg (subset_closure hk))
      simpa only [Metric.mem_closedBall,dist_zero_right] using hp
    obtain ⟨C,hC,h⟩:=actualAllAxisOdd_refined5 X K _ j z (hWeight z) hR g hRad
    refine ⟨C,hC,fun s L₀ hs hL=>?_⟩
    simp_rw [A,actualHullMoving_eq]
    exact h s L₀ hs hL
  obtain ⟨C,hC,h⟩:=actualAngular_eventual A ha (fun E s _=>(E*s)^(j+1)) χ ho hExt v
  refine ⟨C,hC,fun s L₀ hs hL=>?_⟩
  have hh:=h s L₀ hs hL
  simp_rw [A,actualHullMoving_eq] at hh
  exact hh
include hAdd hSmul ho hR hRadius K in
theorem actualHull_coarseEven7 {D:ℝ} (hD:0<D)
    (hWeight:∀ z:ℂ,ActualRotatedEvenWeight X K (label (extremal m n z)) j z)
    (v:SpinSlots m n):
    ∃ C:ℝ,0≤C∧∀ E s L₀:ℝ,0<E→0<s→0<L₀→E*L₀≤1→s≤D*L₀→
      ‖shellRead χ.test (E*s) (S.moving (physicalPoint (X.fields.form (label v)) (E*L₀) 0) (E*L₀) 1)‖≤
        C*((E*L₀)^(j+1)*√(s/L₀)):=by
  let α:Type:={p:ℝ×ℝ×ℝ//0<p.1∧0<p.2.1∧0<p.2.2∧p.1*p.2.2≤1∧p.2.1≤D*p.2.2}
  let A (p:α):SpinSlots m n→ₗ[ℂ](Momentum→H→L[ℂ] H):=actualHullMoving X label hAdd hSmul (p.val.1*p.val.2.2)
  let τ (p:α):=p.val.1*p.val.2.1
  let scale (p:α):=(p.val.1*p.val.2.2)^(j+1)*√(p.val.2.1/p.val.2.2)
  have ha (p:α) (w:SpinSlots m n):RegularBand (A p w):=by
    unfold A
    rw [actualHullMoving_eq]
    exact S.moving_regular _ (mul_nonneg p.property.1.le p.property.2.2.1.le) 1
  have hExt (g:CompactTransfer) (hg:tsupport g.f⊆tsupport χ.f) (z:ℂ)
      (hn:∀ k∈tsupport g.f,⟪k,nullChart z⟫_ℝ≠0):
      ∃ C:ℝ,∀ p:α,‖shellRead g.test (τ p) (A p (extremal m n z))‖≤C*scale p:=by
    have hRad (k:Momentum) (hk:g.test k≠0):‖k‖≤R:=by
      have hp:=hRadius (hg (subset_closure hk))
      simpa only [Metric.mem_closedBall,dist_zero_right] using hp
    obtain ⟨C,hC,h⟩:=actualAllAxisEven_coarse7 X K _ j z (hWeight z) hR hD g hn hRad
    refine ⟨C,fun p=>?_⟩
    unfold A τ scale
    rw [actualHullMoving_eq]
    exact (h p.val.1 p.val.2.1 p.val.2.2 p.property.1 p.property.2.1 p.property.2.2.1
      p.property.2.2.2.1 p.property.2.2.2.2).trans_eq (by ring)
  obtain ⟨C,hC⟩:=angular_estimate A ha τ scale χ ho hExt v
  refine ⟨max C 0,le_max_right _ _,fun E s L₀ hE hs hL he hsl=>?_⟩
  let p:α:=⟨(E,s,L₀),hE,hs,hL,he,hsl⟩
  have h:=hC p
  change ‖shellRead χ.test (E*s) (actualHullMoving X label hAdd hSmul (E*L₀) v)‖≤C*((E*L₀)^(j+1)*√(s/L₀)) at h
  rw [actualHullMoving_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
include hAdd hSmul ho hR hRadius K in
theorem actualHull_coarseOdd7 {D:ℝ} (hD:0<D)
    (hWeight:∀ z:ℂ,ActualRotatedOddWeight X (label (extremal m n z)) j z)
    (v:SpinSlots m n):
    ∃ C:ℝ,0≤C∧∀ E s L₀:ℝ,0<E→0<s→0<L₀→E*L₀≤1→s≤D*L₀→
      ‖shellRead χ.test (E*s) (S.moving (physicalPoint (X.fields.form (label v)) (E*L₀) 0) (E*L₀) 1)‖≤
        C*((E*L₀)^(j+1)*(s/L₀)^((3:ℝ)/2)):=by
  let α:Type:={p:ℝ×ℝ×ℝ//0<p.1∧0<p.2.1∧0<p.2.2∧p.1*p.2.2≤1∧p.2.1≤D*p.2.2}
  let A (p:α):SpinSlots m n→ₗ[ℂ](Momentum→H→L[ℂ] H):=actualHullMoving X label hAdd hSmul (p.val.1*p.val.2.2)
  let τ (p:α):=p.val.1*p.val.2.1
  let scale (p:α):=(p.val.1*p.val.2.2)^(j+1)*(p.val.2.1/p.val.2.2)^((3:ℝ)/2)
  have ha (p:α) (w:SpinSlots m n):RegularBand (A p w):=by
    unfold A
    rw [actualHullMoving_eq]
    exact S.moving_regular _ (mul_nonneg p.property.1.le p.property.2.2.1.le) 1
  have hExt (g:CompactTransfer) (hg:tsupport g.f⊆tsupport χ.f) (z:ℂ)
      (_hn:∀ k∈tsupport g.f,⟪k,nullChart z⟫_ℝ≠0):
      ∃ C:ℝ,∀ p:α,‖shellRead g.test (τ p) (A p (extremal m n z))‖≤C*scale p:=by
    have hRad (k:Momentum) (hk:g.test k≠0):‖k‖≤R:=by
      have hp:=hRadius (hg (subset_closure hk))
      simpa only [Metric.mem_closedBall,dist_zero_right] using hp
    obtain ⟨C,hC,h⟩:=actualAllAxisOdd_coarse7 X K _ j z (hWeight z) hR hD g hRad
    refine ⟨C,fun p=>?_⟩
    unfold A τ scale
    rw [actualHullMoving_eq]
    exact (h p.val.1 p.val.2.1 p.val.2.2 p.property.1 p.property.2.1 p.property.2.2.1
      p.property.2.2.2.1 p.property.2.2.2.2).trans_eq (by ring)
  obtain ⟨C,hC⟩:=angular_estimate A ha τ scale χ ho hExt v
  refine ⟨max C 0,le_max_right _ _,fun E s L₀ hE hs hL he hsl=>?_⟩
  let p:α:=⟨(E,s,L₀),hE,hs,hL,he,hsl⟩
  have h:=hC p
  change ‖shellRead χ.test (E*s) (actualHullMoving X label hAdd hSmul (E*L₀) v)‖≤C*((E*L₀)^(j+1)*(s/L₀)^((3:ℝ)/2)) at h
  rw [actualHullMoving_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
#print axioms XuGap.actualHull_refinedEven6
#print axioms XuGap.actualHull_refinedOdd5
#print axioms XuGap.actualHull_coarseEven7
#print axioms XuGap.actualHull_coarseOdd7
end XuGap
