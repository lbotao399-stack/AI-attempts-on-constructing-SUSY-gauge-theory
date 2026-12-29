import D4Bridge.FiniteSensors

/-! Split a finite family of defects using one linear map into the original finite-dimensional space. The splitting is fixed before the measured curve is supplied. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
theorem sensor_repair {ι : Type} (W : Submodule ℂ U) [FiniteDimensional ℂ W]
    (L : ι → U →ₗ[ℂ] ℂ) :
    ∃ a : (sensors W L → ℂ) →ₗ[ℂ] U, ∀ x ∈ W,
      (x - a (fun i => L i.1 x) ∈ W) ∧ ∀ k, L k (x - a (fun i => L i.1 x)) = 0 := by
  let e : W →ₗ[ℂ] (sensors W L → ℂ) :=
    LinearMap.pi fun i => (L i.1).comp W.subtype
  obtain ⟨b,hb⟩ := e.rangeRestrict.exists_rightInverse_of_surjective e.range_rangeRestrict
  obtain ⟨a,ha⟩ := b.exists_extend
  refine ⟨W.subtype.comp a,?_⟩
  intro x hx
  let u : W := ⟨x,hx⟩
  have he : e (a (e u)) = e u := by
    have h₁ : a (e u) = b (e.rangeRestrict u) := LinearMap.congr_fun ha (e.rangeRestrict u)
    rw [h₁]
    exact congrArg Subtype.val (LinearMap.congr_fun hb (e.rangeRestrict u))
  have mem : x - W.subtype (a (e u)) ∈ W := W.sub_mem hx (a _).2
  refine ⟨mem,sensors_detect (L := L) mem ?_⟩
  intro k hk
  rw [map_sub,sub_eq_zero]
  exact (congrFun he (⟨k,hk⟩ : sensors W L)).symm

def repairMap {ι : Type} (W : Submodule ℂ U) [FiniteDimensional ℂ W]
    (L : ι → U →ₗ[ℂ] ℂ) : Module.End ℂ U :=
  LinearMap.id - (sensor_repair W L).choose.comp (LinearMap.pi fun i => L i.1)

theorem repair_exact {ι : Type} {W : Submodule ℂ U} [FiniteDimensional ℂ W]
    (L : ι → U →ₗ[ℂ] ℂ) {x : U} (h : x ∈ W) :
    repairMap W L x ∈ W ∧ ∀ k, L k (repairMap W L x) = 0 :=
  (sensor_repair W L).choose_spec x h

#print axioms XuGap.NativeSchwartz.sensor_repair
#print axioms XuGap.NativeSchwartz.repairMap
#print axioms XuGap.NativeSchwartz.repair_exact
end XuGap.NativeSchwartz
