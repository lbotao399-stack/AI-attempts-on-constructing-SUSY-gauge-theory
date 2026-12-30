import MassLift.BothSides

/-! A shrinking coefficient error times bounded readings. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Module
variable {ι H : Type*} [AddCommGroup H] [Module ℂ H] {l : Filter ι} {d : ℕ}

theorem shrinking_read (e : Basis (Fin d) ℂ H)
    (f : ι → H →ₗ[ℂ] ℂ) (b : ∀ V, ∃ C : ℝ, ∀ᶠ i in l, ‖f i V‖ ≤ C)
    {x : ι → Fin d → ℂ} (hx : Tendsto x l (𝓝 0)) :
    Tendsto (fun i => f i (e.equivFun.symm (x i))) l (𝓝 0) := by
  have one (j : Fin d) : Tendsto (fun i => x i j * f i (e j)) l (𝓝 0) := by
    obtain ⟨C,hC⟩ := b (e j)
    have h : Tendsto (fun i => x i j) l (𝓝 0) := tendsto_pi_nhds.1 hx j
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun i => ‖x i j‖ * C) ?_ ?_
    · filter_upwards [hC] with i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
    · simpa using (tendsto_zero_iff_norm_tendsto_zero.1 h).mul_const C
  have t : Tendsto (fun i => readout (fun j => f i (e j)) (x i)) l (𝓝 0) := by
    simpa only [readout, Finset.sum_const_zero] using
      (tendsto_finset_sum (f := fun j i => x i j * f i (e j)) (a := fun _ => 0)
        Finset.univ (fun j _ => one j))
  exact t.congr' (Eventually.of_forall fun i => read_coordinates e (f i) (x i))

theorem near_read (e : Basis (Fin d) ℂ H) (f g : ι → H →ₗ[ℂ] ℂ)
    (b : ∀ V, ∃ C : ℝ, ∀ᶠ i in l, ‖g i V‖ ≤ C)
    (h : ∀ V, Tendsto (fun i => f i V - g i V) l (𝓝 0))
    {x z : ι → Fin d → ℂ} {B : ℝ} (hx : ∀ᶠ i in l, ‖x i‖ ≤ B)
    (hz : Tendsto (fun i => x i - z i) l (𝓝 0)) :
    Tendsto (fun i => f i (e.equivFun.symm (x i)) - g i (e.equivFun.symm (z i)))
      l (𝓝 0) := by
  have h₁ := variable_read e hx (fun i => f i - g i) h
  have h₂ := shrinking_read e g b hz
  simpa only [LinearMap.sub_apply, map_sub, sub_add_sub_cancel, add_zero] using h₁.add h₂

#print axioms MassLift.shrinking_read
#print axioms MassLift.near_read

end MassLift
end
