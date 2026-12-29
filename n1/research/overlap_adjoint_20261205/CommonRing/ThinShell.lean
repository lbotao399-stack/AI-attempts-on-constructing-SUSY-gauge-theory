import CommonRing.ThinSignal
import CommonRing.ThinWard

/-! Curl, Theorem 1(b,c). The weight-two argument and separation are made in the
common field algebra. No injectivity of a selected vacuum representation is used. -/
noncomputable section
open Filter Topology Module
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2200000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {A : CurlLine V} (F : ThinDensity A)

structure ThinShell where
  D : Type
  l : Filter D
  live : NeBot l
  M : D → ℝ
  scale : Tendsto M l atTop
  U : Type
  [ug : AddCommGroup U]
  [um : Module ℂ U]
  E : Type
  [eg : NormedAddCommGroup E]
  [em : NormedSpace ℂ E]
  [dim : FiniteDimensional ℂ E]
  source : U →ₗ[ℂ] V
  embed : E →ₗ[ℂ] V
  faithful : Function.Injective embed
  Q : U →ₗ[ℂ] E
  action : ∀ u, embed (Q u) = A.bar 1 (source u)
  P : Module.End ℂ E
  two : Module.End ℂ U
  equivariant : ∀ u, P (Q u) = Q (two u)
  weight : Submodule ℂ V
  multiplicity : finrank ℂ weight = 1
  field : A.B ∈ weight
  project : ∀ u, source (two u) ∈ weight
  signal : ThinSignal l M A.B F.φ P
  ward : ThinWard F l M Q signal.column

attribute [local instance] ThinShell.ug ThinShell.um ThinShell.eg ThinShell.em ThinShell.dim
variable {F} (T : ThinShell F)

theorem ThinShell.weight_two (u : T.U) : ∃ z : ℂ, z • A.B = T.source (T.two u) := by
  let a : T.weight := ⟨A.B,T.field⟩
  let w : T.weight := ⟨T.source (T.two u),T.project u⟩
  have ha : a ≠ 0 := fun h => T.signal.left.nonzero (congrArg Subtype.val h)
  obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ) a ha).mp T.multiplicity w
  exact ⟨z,congrArg Subtype.val hz⟩

theorem ThinShell.vanish (closed : A.bar 1 A.B = 0) (u : T.U) : T.P (T.Q u) = 0 := by
  obtain ⟨z,hz⟩ := T.weight_two u
  apply T.faithful
  rw [T.equivariant,T.action,← hz,map_smul,closed,smul_zero,map_zero]

include T in
theorem ThinShell.nonzero : A.bar 1 A.B ≠ 0 := by
  intro closed
  letI := T.live
  exact T.signal.survives T.scale (T.ward.projected closed T.scale T.P (T.vanish closed))

include T in
theorem ThinShell.unique : ∃! z : ℂ, A.bar 0 A.R = A.bar 1 (z • A.B) := by
  obtain ⟨z,hz⟩ := A.primitive T.nonzero
  refine ⟨z,hz,fun w hw => ?_⟩
  have h : A.bar 1 (w • A.B) = A.bar 1 (z • A.B) := hw.symm.trans hz
  rw [map_smul,map_smul] at h
  exact smul_left_injective ℂ T.nonzero h

#print axioms XuGap.NativeSchwartz.ThinShell
#print axioms XuGap.NativeSchwartz.ThinShell.weight_two
#print axioms XuGap.NativeSchwartz.ThinShell.vanish
#print axioms XuGap.NativeSchwartz.ThinShell.nonzero
#print axioms XuGap.NativeSchwartz.ThinShell.unique
end XuGap.NativeSchwartz
