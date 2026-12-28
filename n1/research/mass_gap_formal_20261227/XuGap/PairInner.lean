import XuGap.ChargeScale

/-!
# Both supervariations of the separated product in the original sector

The sign on the second term is determined before taking the limit.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {p q : Bool} {u : WeylPair} {v w : V} {Δ Γ E K : ℝ}
    (d : LowComponent C p v Δ) (hu : spinRay u 0 = 1)
variable (f : LowComponent C p w Γ) (hx : x ≠ 0)

include d f hu hx in
theorem LowComponent.pair_left :
    UniformSlice Z (1+‖x‖) true
      (Z.innerQ u (C.scaledPair x v w (Δ+Γ))) := by
  have k : x ≠ -x := by simpa only [one_smul] using two_sites zero_lt_one hx
  have a := d.left hu
  have b := f.left hu
  have h₁ := a.opposite f hx
  have h₂ := d.opposite b hx
  rw [show ((!p) ^^ p) = true by cases p <;> rfl] at h₁
  rw [show (p ^^ (!p)) = true by cases p <;> rfl] at h₂
  apply (h₁.add (h₂.scale (if p then (-1:ℂ) else 1))).congr
  intro e c hc
  change C.scaledPair x (F.leftHook.q u v) w (Δ+1/2+Γ) e c +
    (if p then (-1:ℂ) else 1) • C.scaledPair x v (F.leftHook.q u w) (Δ+(Γ+1/2)) e c =
    bandAct (Z.columnQ e u c) false (C.scaledPair x v w (Δ+Γ) e c)
  rw [C.scaledPair_eq e a.parity.1 f.parity.1 k,
    C.scaledPair_eq e d.parity.1 b.parity.1 k,C.scaledPair_eq e d.parity.1 f.parity.1 k]
  have hl := C.pair_Q e k u d.parity.1 f.parity.1 hc
  rw [show (p ^^ p) = false by cases p <;> rfl] at hl
  exact charge_split e _ _ _ _ p Δ Γ hl

include d f hu hx in
theorem LowComponent.pair_right :
    UniformSlice Z (1+‖x‖) true
      (Z.innerBar u (C.scaledPair x v w (Δ+Γ))) := by
  have k : x ≠ -x := by simpa only [one_smul] using two_sites zero_lt_one hx
  have a := d.right hu
  have b := f.right hu
  have h₁ := a.opposite f hx
  have h₂ := d.opposite b hx
  rw [show ((!p) ^^ p) = true by cases p <;> rfl] at h₁
  rw [show (p ^^ (!p)) = true by cases p <;> rfl] at h₂
  apply (h₁.add (h₂.scale (if p then (-1:ℂ) else 1))).congr
  intro e c hc
  change C.scaledPair x (F.rightHook.q (conj u) v) w (Δ+1/2+Γ) e c +
    (if p then (-1:ℂ) else 1) • C.scaledPair x v (F.rightHook.q (conj u) w) (Δ+(Γ+1/2)) e c =
    bandAct (Z.columnBar e u c) false (C.scaledPair x v w (Δ+Γ) e c)
  rw [C.scaledPair_eq e a.parity.1 f.parity.1 k,
    C.scaledPair_eq e d.parity.1 b.parity.1 k,C.scaledPair_eq e d.parity.1 f.parity.1 k]
  have hl := C.pair_bar e k (conj u) d.parity.1 f.parity.1 hc
  rw [starRingEnd_self_apply,show (p ^^ p) = false by cases p <;> rfl] at hl
  exact charge_split e _ _ _ _ p Δ Γ hl

include d f hu hx in
theorem LowComponent.pair_inner :
    InnerSlices Z (1+‖x‖) u (C.scaledPair x v w (Δ+Γ)) :=
  ⟨d.pair_left hu f hx,d.pair_right hu f hx⟩

#print axioms XuGap.LowComponent.pair_left
#print axioms XuGap.LowComponent.pair_right
#print axioms XuGap.LowComponent.pair_inner

end XuGap
