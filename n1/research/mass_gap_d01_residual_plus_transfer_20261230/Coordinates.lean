import MassLift.Solve
import MassLift.OrderOfLimits

/-! Pass from probe coordinates to arbitrary bounded insertions. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Module
variable {d : ℕ} {ι D : Type*} {l : Filter ι}
/-- Ordered limits of numbers on one pair of index sequences. -/
def stages : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

theorem vanish_stages {F : ℕ → ℕ → ℂ} (h : Vanish F) :
    Tendsto (fun p : ℕ × ℕ => F p.1 p.2) stages (𝓝 0) :=
  Filter.Tendsto.curry (f := F) h

theorem stable {x : ι → Fin d → ℂ} {B : ℝ}
    (hx : ∀ᶠ i in l, ‖x i‖ ≤ B) {A : ι → Fin d → ℂ}
    (ha : ∀ k, Tendsto (fun i => A i k) l (𝓝 0)) :
    Tendsto (fun i => readout (A i) (x i)) l (𝓝 0) := by
  have one (k : Fin d) : Tendsto (fun i => x i k * A i k) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun i => B * ‖A i k‖) ?_ ?_
    · filter_upwards [hx] with i hi
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (x i) k).trans hi) (norm_nonneg _)
    · simpa using (tendsto_zero_iff_norm_tendsto_zero.1 (ha k)).const_mul B
  simpa only [Finset.sum_const_zero] using
    (tendsto_finset_sum (f := fun k i => x i k * A i k) (a := fun _ => 0)
      Finset.univ (fun k _ => one k))

variable [AddCommGroup D] [Module ℂ D]

theorem read_coordinates (e : Basis (Fin d) ℂ D) (f : D →ₗ[ℂ] ℂ) (x : Fin d → ℂ) :
    readout (fun j => f (e j)) x = f (e.equivFun.symm x) := by
  rw [Basis.equivFun_symm_apply, map_sum]
  simp only [readout, map_smul, smul_eq_mul]

/-- Test convergence of a linear functional on a fixed basis.
There is no convergence premise on the vector to which it is applied. -/
theorem variable_read (e : Basis (Fin d) ℂ D) {x : ι → Fin d → ℂ} {B : ℝ}
    (hx : ∀ᶠ i in l, ‖x i‖ ≤ B) (f : ι → D →ₗ[ℂ] ℂ)
    (h : ∀ V, Tendsto (fun i => f i V) l (𝓝 0)) :
    Tendsto (fun i => f i (e.equivFun.symm (x i))) l (𝓝 0) := by
  apply (stable hx (A := fun i j => f i (e j)) (fun j => h (e j))).congr'
  exact Eventually.of_forall fun i => read_coordinates e (f i) (x i)

theorem match_by_probes [FiniteDimensional ℂ D] {J : Type*}
    (e : Basis (Fin d) ℂ D) (A : ι → J → D →ₗ[ℂ] ℂ) (L : J → D →ₗ[ℂ] ℂ)
    (h : ∀ j V, Tendsto (fun i => A i j V) l (𝓝 (L j V)))
    (sep : ∀ V, (∀ j, L j V = 0) → V = 0)
    {b : ι → J → ℂ} (hb : ∀ j, ∃ M, ∀ᶠ i in l, ‖b i j‖ ≤ M)
    (T : ι → D →ₗ[ℂ] D) (w : ι → D)
    (ker : ∀ i V, T i V = 0 → ∀ j, A i j V = 0)
    (match_target : ∀ i V, T i V = w i → ∀ j, A i j V = b i j) :
    ∃ (x : ι → Fin d → ℂ) (B : ℝ), 0 < B ∧
      ∀ᶠ i in l, Function.Bijective (T i) ∧
        T i (e.equivFun.symm (x i)) = w i ∧ ‖x i‖ ≤ B := by
  refine bounded_choice (A := fun i j k => A i j (e k)) (L := fun j k => L j (e k))
    (fun j k => h j (e k)) ?_ hb e.equivFun.symm T w ?_ ?_
  · intro x hh
    apply e.equivFun.symm.injective
    rw [map_zero]
    apply sep
    intro j
    rw [← read_coordinates]
    exact hh j
  · intro i x hx j
    exact (read_coordinates e (A i j) x).trans (ker _ _ hx j)
  · intro i x hx j
    exact (read_coordinates e (A i j) x).trans (match_target _ _ hx j)

#print axioms MassLift.stages
#print axioms MassLift.vanish_stages
#print axioms MassLift.stable
#print axioms MassLift.read_coordinates
#print axioms MassLift.variable_read
#print axioms MassLift.match_by_probes

end MassLift
end
