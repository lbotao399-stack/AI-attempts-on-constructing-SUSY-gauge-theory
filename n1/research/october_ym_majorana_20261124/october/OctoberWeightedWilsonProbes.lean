-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonLatticeProbes

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills Filter MeasureTheory Metric
open scoped Topology

/-- Transfer any weighted unselected short-distance law to one sequence of
    normalized local measurements of the finite Wilson law. The user may
    prescribe the support radii before the two cutoff sequences are selected. -/
theorem weighted_lattice_probes {g : GaugeGroup} {C : WilsonFamily g}
    {p : ℕ → ℕ} {T : Hierarchy C} (props : T.Properties p)
    (n : ℕ → ℕ) (fields : ∀ j, Fin (n j) → T.Tag)
    (x : ∀ j, Points (n j)) (sep : ∀ j, x j ∈ WilsonFamily.separated (n j))
    (r : ℕ → ℝ) (rad : ∀ j, 0 < r j) (a : ℕ → ℂ) (z : ℂ)
    (limit : Tendsto (fun j => a j*T.correlation none (fields j) (x j)) atTop (𝓝 z)) :
    ∃ (v : ∀ j, Fin (n j) → C.Token) (t : ∀ j, WilsonFamily.SeparatedTest (n j)) (q N : ℕ → ℕ),
      (∀ j, T.project ∘ v j = fields j) ∧ StrictMono q ∧ StrictMono N ∧
      (∀ j, tsupport (t j) ⊆ ball (x j) (r j) ∧ (∀ y, 0 ≤ (t j y).re ∧ (t j y).im = 0) ∧
        (∫ y, t j y) = 1) ∧
      ∀ M : ℕ → ℕ, (∀ᶠ j in atTop, N j ≤ M j) →
        Tendsto (fun j => a j * C.smear (M j) (p (q j)) (v j) (t j)) atTop (𝓝 z) := by
  let ε (j : ℕ) := (1 / ((j:ℝ)+1)) / (1+‖a j‖)
  have pos (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  obtain ⟨v,t,q,fieldsEq,qstrict,tests,close⟩ :=
    physical_lattice_probes props n fields x sep r ε rad pos
  choose b bounds using fun j => close j (q j) le_rfl
  let N : ℕ → ℕ := Nat.rec (b 0) (fun j prev => max (b (j+1)) (prev+1))
  have strict : StrictMono N := strictMono_nat_of_lt_succ fun j =>
    (Nat.lt_succ_self (N j)).trans_le (le_max_right ..)
  have floor (j : ℕ) : b j ≤ N j := by cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_left ..
  refine ⟨v,t,q,N,fieldsEq,qstrict,strict,tests,?_⟩
  intro M fast
  apply limit.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [fast] with j hj
  have small := (bounds j (M j) ((floor j).trans hj)).le
  change dist (a j * _) (a j * _) ≤ _
  rw [dist_comm,dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
  calc
    _ ≤ ‖a j‖ * ε j := mul_le_mul_of_nonneg_left small (norm_nonneg _)
    _ ≤ (1+‖a j‖)*ε j := mul_le_mul_of_nonneg_right (by linarith) (pos j).le
    _ = _ := by dsimp only [ε]; field_simp

end OctoberRecovery
#print axioms OctoberRecovery.weighted_lattice_probes
