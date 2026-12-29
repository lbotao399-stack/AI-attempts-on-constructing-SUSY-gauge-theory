import PhysicalSelection.FixedTurns
import PhysicalSelection.WeakRemainder
import CommonRing.RawPair

/-! The separated words measure the two columns already used in the common
complex. Require only a bounded distance of the actual pair from the
finite-dimensional space of one-field insertions and the empty word. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2400000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    (C : CommonRead F S ξ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Ω : H)
    (field : E →ₗ[ℂ] H) (T : FixedTurns S) (Φ : Fin T.n → ℝ → H)

structure SeparatedPrice where
  word : S.I → H
  total : Dense (↑(Submodule.span ℂ (range word)) : Set H)
  empty : ∀ i, C.field (C.word i) C.one = ⟪word i,Ω⟫_ℂ
  single : ∀ i x, C.field (C.word i) (C.inc x) = ⟪word i,field x⟫_ℂ
  pair : ∀ k i, ∀ᶠ t in atTop,
    C.product (T.g k) t (C.word i) F.φ F.φ = ⟪word i,Φ k t⟫_ℂ
  bound : ∀ k, ∃ b : ℝ, ∀ᶠ t in atTop, ∃ z : ℂ × E, ‖Φ k t - sendWithUnit Ω field z‖ ≤ b

variable {C Ω field T Φ} (B : RawPair C) (R : SeparatedPrice C Ω field T Φ)

include B R in
theorem SeparatedPrice.weak (k : Fin T.n) (u : H) :
    Tendsto (fun t => ⟪u,Φ k t - ξ • Ω - field (S.act (T.g k) (C.D t))⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨b,h⟩ := R.bound k
  refine weak_remainder R.word R.total _ ?_ (LinearMap.range (sendWithUnit Ω field)) b ?_ u
  · intro i
    refine (B.expansion (T.g k) i).congr' ?_
    filter_upwards [R.pair k i] with t ht
    rw [ht,R.empty,R.single,inner_sub_right,inner_sub_right,inner_smul_right]
  · filter_upwards [h] with t ht
    obtain ⟨z,hz⟩ := ht
    let a := (ξ,S.act (T.g k) (C.D t))
    refine ⟨(sendWithUnit Ω field).rangeRestrict (z-a),?_⟩
    change ‖_ - sendWithUnit Ω field (z-a)‖ ≤ b
    rw [map_sub,← sub_add_eq_sub_sub (Φ k t) (ξ • Ω) (field (S.act (T.g k) (C.D t)))]
    change ‖Φ k t - sendWithUnit Ω field a - (sendWithUnit Ω field z - sendWithUnit Ω field a)‖ ≤ b
    rw [sub_sub_sub_cancel_right]
    exact hz

include B R in
theorem SeparatedPrice.exact (u : H) (z : ℂ)
    (ward : ∀ y, ⟪u,field (S.variation y)⟫_ℂ = 0)
    (common : ∀ k, ∀ᶠ t in atTop, ⟪u,Φ k t⟫_ℂ = z) :
    z = ξ * ⟪u,Ω⟫_ℂ := by
  apply sub_eq_zero.mp
  refine T.force C.separated ((innerSL ℂ u).toLinearMap.comp field) ward _ (fun k => ?_)
  apply (SeparatedPrice.weak B R k u).congr'
  filter_upwards [common k] with t ht
  rw [inner_sub_right,inner_sub_right,inner_smul_right,ht]
  rfl

#print axioms XuGap.NativeSchwartz.SeparatedPrice
#print axioms XuGap.NativeSchwartz.SeparatedPrice.weak
#print axioms XuGap.NativeSchwartz.SeparatedPrice.exact
end XuGap.NativeSchwartz
