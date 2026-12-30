import SelectedSector.Highest

/-! The diagonal Hamiltonian acts with the positive integer 2j on
highest representatives. Only the quotient calculation on generators
is needed. Lower-dimensional terms and exact inputs may survive. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {E : Type} [AddCommGroup E] [Module ℂ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {Z : Submodule ℂ E}
variable {Y V U : Type} [AddCommGroup Y] [Module ℂ Y] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [AddCommGroup U] [Module ℂ U]
    {b : Y →ₗ[ℂ] E}

variable {D : Highest b Z H V U}

structure Cartan (D : Highest b Z H V U) where
  twiceSpin : ℕ
  pos : 0 < twiceSpin
  κ : ℂ
  nonzero : κ ≠ 0
  representatives : Set H
  decompose : D.closed ≤ Submodule.span ℂ representatives ⊔ LinearMap.range D.freeB
  boundary : ∀ y, D.freeShell (D.freeB y) ∈ LinearMap.range D.freeB
  diagonal : ∀ x ∈ representatives,
    D.freeShell x - (κ * (twiceSpin:ℂ)) • x ∈ LinearMap.range D.freeB

variable (K : Cartan D)

omit [FiniteDimensional ℂ H] in
theorem Cartan.action (x : H) (hx : x ∈ D.closed) :
    D.freeShell x - (K.κ * (K.twiceSpin:ℂ)) • x ∈ LinearMap.range D.freeB := by
  let f : H →ₗ[ℂ] H := D.freeShell.toLinearMap - (K.κ * (K.twiceSpin:ℂ)) • LinearMap.id
  suffices h : Submodule.span ℂ K.representatives ⊔ LinearMap.range D.freeB ≤
      (LinearMap.range D.freeB).comap f from h (K.decompose hx)
  refine sup_le (Submodule.span_le.mpr ?_) ?_
  · exact fun x h => K.diagonal x h
  rintro _ ⟨y,rfl⟩
  exact Submodule.sub_mem _ (K.boundary y)
    (Submodule.smul_mem _ _ (LinearMap.mem_range_self D.freeB y))

include K in
theorem Cartan.highest : Z ≤ LinearMap.range b := by
  have hc := mul_ne_zero K.nonzero (Nat.cast_ne_zero (R:=ℂ) |>.mpr K.pos.ne')
  exact le_trans (D.transport.rigid hc K.action) inf_le_right

#print axioms XuGap.SelectedSector.Cartan
#print axioms XuGap.SelectedSector.Cartan.action
#print axioms XuGap.SelectedSector.Cartan.highest
end XuGap.SelectedSector
