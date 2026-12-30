import SectorRunning.Iterated

/-! No uniformity in shift or in the bump index is needed. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
variable {J : Type} [Fintype J] {X : Type} [MetricSpace X]

theorem choose_common {x : J → ℕ → ℕ → ℕ → X} {c : J → X}
    (a : ∀ i, ThreeLimits (x i) (c i))
    {P : ℕ → ℕ → Prop} (hP : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ k h n : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto h atTop atTop ∧
      Tendsto n atTop atTop ∧ (∀ m, P (k m) (n m)) ∧
      ∀ i, Tendsto (fun m => x i (k m) (h m) (n m)) atTop (𝓝 (c i)) := by
  have he (j : ℕ) : ∃ k h n : ℕ, j ≤ k ∧ j ≤ h ∧ j ≤ n ∧ P k n ∧
      ∀ i, dist (x i k h n) (c i) < 1 / ((j:ℝ) + 1) := by
    have hb := simultaneous_three a (ε := 1 / ((j:ℝ) + 1)) (by positivity)
    obtain ⟨k,hk,hh⟩ := ((eventually_ge_atTop j).and hb).exists
    obtain ⟨h,hu,hn⟩ := ((eventually_ge_atTop j).and hh).exists
    obtain ⟨n,hv,hp,hx⟩ := ((eventually_ge_atTop j).and ((hP k).and hn)).exists
    exact ⟨k,h,n,hk,hu,hv,hp,hx⟩
  choose k h n hw using he
  refine ⟨k,h,n,tendsto_atTop_mono (fun j => (hw j).1) tendsto_id,
    tendsto_atTop_mono (fun j => (hw j).2.1) tendsto_id,
    tendsto_atTop_mono (fun j => (hw j).2.2.1) tendsto_id,
    fun j => (hw j).2.2.2.1,fun i => ?_⟩
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun j => ((hw j).2.2.2.2 i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)

#print axioms SectorRunning.choose_common

end SectorRunning
end
