import LocalBounds.GraphPower
import LocalBounds.WeightedDomain
/-! Compare the discrete spectral weight to the exact graph norm,
with the same exponent and constant one. Both are defined on D. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

theorem Compose.panel_graph (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (u : D) (j n : ℕ) :
    (1+(j:ℝ))^n * ‖s.panel j u‖ ≤ ‖s.panel j (graphPower s n u)‖ := by
  induction n with
  | zero => simp [graphPower]
  | succ n ih =>
    let y := ((1+s.energy)^n) u
    let x := s.part j y
    have e : s.panel j (graphPower s (n+1) u) = ((x + s.energy x : D) : H) := by
      unfold graphPower
      rw [LinearMap.comp_apply,pow_succ',Module.End.mul_apply,LinearMap.add_apply,
        Module.End.one_apply]
      change s.panel j ((y:H)+(s.energy y:H)) = _
      rw [map_add,s.panel_reduce]
      rfl
    rw [e,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      (power_step (s:=s) x (s.shell_lower pos j _ (s.part_mem j y)))

theorem Compose.panel_square (s : Sector D) (x : H) (a : ℕ → ℝ) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, a j • s.panel j x‖^2 =
      ∑ j ∈ Finset.range N, ‖a j • s.panel j x‖^2 := by
  let v : ℕ → H := fun j => a j • s.panel j x
  have e : ⟪∑ j ∈ Finset.range N, v j, ∑ j ∈ Finset.range N, v j⟫_ℂ =
      ∑ j ∈ Finset.range N, ⟪v j,v j⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_sum]
    refine Finset.sum_eq_single_of_mem j hj ?_
    intro k _ h
    simp only [v,← Complex.coe_smul,inner_smul_left,inner_smul_right]
    rw [← ContinuousLinearMap.adjoint_inner_left,s.panel_self,
      ← ContinuousLinearMap.mul_apply,s.disjoint h]
    simp
  have r := congrArg Complex.re e
  rw [Complex.re_sum] at r
  simpa only [show ∀ y : H, (⟪y,y⟫_ℂ).re = ‖y‖^2 from
    fun y => inner_self_eq_norm_sq (𝕜:=ℂ) y] using r

theorem Compose.weight_graph (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (u : D) (n : ℕ) : ‖energyWeight s n u‖ ≤ ‖graphPower s n u‖ := by
  refine le_of_tendsto_of_tendsto (weight_limit n s u).norm
    (s.panels_limit (graphPower s n u)).norm (Eventually.of_forall fun N => ?_)
  have e := panel_square s (graphPower s n u) (fun _ => 1) N
  simp only [one_smul] at e
  change ‖energyWeight s n (s.trunc N u)‖ ≤ ‖∑ k ∈ Finset.range N, s.panel k (graphPower s n u)‖
  rw [weight_trunc]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [panel_square s (u:H) (fun j => (1+(j:ℝ))^n) N,e]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+(j:ℝ))^n)]
  exact pow_le_pow_left₀ (by positivity) (panel_graph pos u j n) 2

#print axioms XuGap.Compose.panel_graph
#print axioms XuGap.Compose.panel_square
#print axioms XuGap.Compose.weight_graph
end XuGap
