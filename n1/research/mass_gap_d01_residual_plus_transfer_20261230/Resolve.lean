import MassLift.Coordinates

/-! The recovered direction converges, even when the target is outside the label space. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Module
variable {ι J D : Type*} {l : Filter ι} {d : ℕ}
variable [AddCommGroup D] [Module ℂ D]

theorem read_limit (e : Basis (Fin d) ℂ D) (f : ι → D →ₗ[ℂ] ℂ) (g : D →ₗ[ℂ] ℂ)
    (h : ∀ V, Tendsto (fun i => f i V) l (𝓝 (g V)))
    {x : ι → Fin d → ℂ} {y : Fin d → ℂ} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => f i (e.equivFun.symm (x i))) l (𝓝 (g (e.equivFun.symm y))) := by
  simp_rw [← read_coordinates]
  exact readout_tendsto (fun k => h (e k)) hx

theorem fixed_tests (e : Basis (Fin d) ℂ D) (f : ι → D →ₗ[ℂ] ℂ) (g : D →ₗ[ℂ] ℂ)
    (h : ∀ V, Tendsto (fun i => f i V) l (𝓝 (g V)))
    {x : ι → Fin d → ℂ} {B : ℝ} (hx : ∀ᶠ i in l, ‖x i‖ ≤ B) {b : ℂ}
    (hb : Tendsto (fun i => f i (e.equivFun.symm (x i))) l (𝓝 b)) :
    Tendsto (fun i => g (e.equivFun.symm (x i))) l (𝓝 b) := by
  have ht := variable_read e hx (fun i => g - f i) (fun V => by
    simpa using (tendsto_const_nhds (x := g V) (f := l)).sub (h V))
  simpa only [LinearMap.sub_apply, sub_add_cancel, zero_add] using ht.add hb

theorem read_cluster (e : Basis (Fin d) ℂ D)
    (g : D →ₗ[ℂ] ℂ) {x : ι → Fin d → ℂ} {b : ℂ}
    (hb : Tendsto (fun i => g (e.equivFun.symm (x i))) l (𝓝 b))
    {y : Fin d → ℂ} (hy : MapClusterPt y l x) :
    g (e.equivFun.symm y) = b := by
  have hc := read_limit e (fun _ : Fin d → ℂ => g) g
    (fun _ => tendsto_const_nhds) (tendsto_id : Tendsto id (𝓝 y) (𝓝 y))
  exact eq_of_nhds_neBot ((hy.tendsto_comp hc).clusterPt.mono hb)

theorem identify [l.NeBot] (e : Basis (Fin d) ℂ D) (A : ι → J → D →ₗ[ℂ] ℂ)
    (L : J → D →ₗ[ℂ] ℂ) (h : ∀ j V, Tendsto (fun i => A i j V) l (𝓝 (L j V)))
    (sep : ∀ V, (∀ j, L j V = 0) → V = 0)
    {x : ι → Fin d → ℂ} {B : ℝ} (hx : ∀ᶠ i in l, ‖x i‖ ≤ B) {b : J → ℂ}
    (hb : ∀ j, Tendsto (fun i => A i j (e.equivFun.symm (x i))) l (𝓝 (b j))) :
    ∃ y : Fin d → ℂ, Tendsto x l (𝓝 y) ∧ ∀ j, L j (e.equivFun.symm y) = b j := by
  have test {y} (hy : MapClusterPt y l x) (j : J) :=
    read_cluster e (L j) (fixed_tests e (fun i => A i j) (L j) (h j) hx (hb j)) hy
  have S := isCompact_closedBall (0 : Fin d → ℂ) B
  have hm : ∀ᶠ i in l, x i ∈ Metric.closedBall (0 : Fin d → ℂ) B :=
    hx.mono fun _ hi => by simpa using hi
  obtain ⟨y, _, hy⟩ := S.exists_mapClusterPt (u := x) (le_principal_iff.2 (mem_map.2 hm))
  refine ⟨y, S.tendsto_nhds_of_unique_mapClusterPt hm ?_, test hy⟩
  intro z _ hz
  apply e.equivFun.symm.injective
  apply sub_eq_zero.1
  exact sep _ fun j => by rw [map_sub, test hz j, test hy j, sub_self]

#print axioms MassLift.read_limit
#print axioms MassLift.fixed_tests
#print axioms MassLift.read_cluster
#print axioms MassLift.identify

end MassLift
end
