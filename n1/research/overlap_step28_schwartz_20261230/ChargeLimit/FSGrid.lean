import ChargeLimit.FSKernels

/-! One global choice of the AP centers, valid simultaneously for every period and every cell. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}

def center (x : Space) : Space := WithLp.toLp 2 fun i => (⌊x i⌋:ℝ) + 1/2

lemma center_eq (hx : x ∈ cell k) : center x = index k := by
  ext i
  change (⌊x i⌋:ℝ) + 1/2 = (label (k i):ℝ) + 1/2
  rw [Annulus.floor_mem hx]

lemma nat_top : Tendsto (fun N : ℕ+ => N.val) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (⟨n+1,by omega⟩:ℕ+)] with N hN
  exact le_trans (Nat.le_succ n) hN

lemma real_top : Tendsto (fun N : ℕ+ => (N.val:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp nat_top

lemma mesh_limit : Tendsto mesh atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop real_top

lemma eventually_four : ∀ᶠ N : ℕ+ in atTop, 4 ≤ N.val :=
  nat_top.eventually (eventually_ge_atTop 4)

lemma eventually_covered (x : Space) : ∀ᶠ N : ℕ+ in atTop, x ∈ boxes N := by
  filter_upwards [eventually_four,real_top.eventually (eventually_ge_atTop (4*‖x‖))] with N n h
  apply Annulus.covered n
  change 4 * ‖x‖ ≤ N.val at h
  linarith

lemma center_data (x : Space) : ∃ N : ℕ+, 4 ≤ N.val ∧ ∃ k : Lattice N, x ∈ cell k := by
  obtain ⟨N,n,h⟩ := (eventually_four.and (eventually_covered x)).exists
  exact ⟨N,n,mem_iUnion.mp h⟩

lemma near (x : Space) : ‖x - center x‖ ≤ 1 := by
  obtain ⟨N,_,k,h⟩ := center_data x
  rw [center_eq h]
  exact Annulus.near h

lemma norm_ratio (x : Space) : ‖x‖ ≤ 2*‖center x‖ := by
  obtain ⟨N,_,k,h⟩ := center_data x
  rw [center_eq h]
  linarith [norm_le_norm_sub_add x (index k),Annulus.near h,(Annulus.range k).1]

end ChargeLimit.FiniteScreen
