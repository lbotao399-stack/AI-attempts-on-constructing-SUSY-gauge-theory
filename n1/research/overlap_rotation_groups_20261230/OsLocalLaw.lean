import OsMonodromy

/-!
# Lifting small endpoint displacements by right multiplication of paths
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {G K : Type} [Group G] [TopologicalSpace G] [Group K]
variable {f : G → K} {U : Set G}
variable [IsTopologicalGroup G] [SimplyConnectedSpace G]

theorem extended_joined (D : Patch f U) (x y : G) (h : JoinedIn U 1 (x⁻¹ * y)) :
    extended D y = extended D x * f (x⁻¹ * y) := by
  obtain ⟨r,hr⟩ := h
  let p := PathConnectedSpace.somePath 1 x
  let q : Path 1 y := {
    toFun := fun t => p t * r t
    continuous_toFun := p.continuous.mul r.continuous
    source' := by simp
    target' := by simp }
  have close : ∀ t, (p t)⁻¹ * q t ∈ U := by
    intro t
    change (p t)⁻¹ * (p t * r t) ∈ U
    rw [inv_mul_cancel_left]
    exact hr t
  exact (transport_unique D (PathConnectedSpace.somePath 1 y) q).trans
    (transport_near D p q close)

theorem extended_local [LocPathConnectedSpace G] (D : Patch f U) (x : G) :
    ∀ᶠ y in 𝓝 x, extended D y = extended D x * f (x⁻¹ * y) := by
  have h := pathComponentIn_mem_nhds (D.opened.mem_nhds D.one)
  have c : Continuous (fun y : G => x⁻¹ * y) := continuous_const.mul continuous_id
  have ev : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ pathComponentIn 1 U :=
    c.continuousAt.preimage_mem_nhds (by simpa using h)
  exact ev.mono (fun y hy => extended_joined D x y hy)

theorem extended_agrees [LocPathConnectedSpace G] (D : Patch f U) :
    extended D =ᶠ[𝓝 1] f := by
  filter_upwards [extended_local D 1] with y hy
  simpa only [extended_one D, inv_one, one_mul] using hy

#print axioms OsReflection.extended_joined
#print axioms OsReflection.extended_local
#print axioms OsReflection.extended_agrees
end OsReflection
