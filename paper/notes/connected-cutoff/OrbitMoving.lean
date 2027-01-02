import OrbitDual

/-! # Cutoff-dependent retained operators converging in L¹

The fixed-probe limit extends along the same cutoff subsequence when the
probe varies in L¹. No pointwise convergence of the probe is used. -/
set_option synthInstance.maxSize 24000
set_option maxRecDepth 6000
set_option maxHeartbeats 600000
namespace Paper.Occupied
open YM YM.Lattice YM.CF YM.CF.Fock YM.CF.Tulip YM.CF.Spire YM.CF.Skye YM.CF.Scree
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
attribute [local instance] opCStarAlgebra

variable {N : Side} {b : ℝ}
local notation "Test" => Orbit N → FC (Single N)
local notation "Marks" => Orbit N →₁[city N] FC (Single N)

theorem retainedRatio_dist_le (v : OrbitVector N)
    (hv : AEStronglyMeasurable v (city N)) (hb : ∀ᵐ u ∂city N, ‖(orbitValue v)⁻¹ • v u‖ ≤ b)
    {F G : Test} (hF : Integrable F (city N)) (hG : Integrable G (city N)) :
    dist (retainedRatio v F) (retainedRatio v G) ≤ b * dist (hF.toL1 F) (hG.toL1 G) := by
  rw [← retainedFunctional_toL1 v hv hb hF,← retainedFunctional_toL1 v hv hb hG,
    dist_eq_norm,dist_eq_norm,← map_sub]
  exact ((retainedFunctional v hv hb).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (retainedFunctional_norm_le v hv hb) (norm_nonneg _))

private theorem moving_test_limit {E : Type} [MetricSpace E] (x : ℕ → E) (y : E)
    (z w : ℕ → ℂ) (a : ℂ) (h : ∀ᶠ n in atTop, dist (z n) (w n) ≤ b * dist (x n) y)
    (hx : Tendsto x atTop (𝓝 y)) (hw : Tendsto w atTop (𝓝 a)) :
    Tendsto z atTop (𝓝 a) := by
  have hd : Tendsto (fun n => b * dist (x n) y) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hx).const_mul b
  refine hw.congr_dist (squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ hd)
  filter_upwards [h] with n hn
  rwa [dist_comm]

/-- The hypothesis `hp` is the fixed-test conclusion of `orbit_operator_subsequence`. -/
theorem orbit_operator_varying (v : ℕ → OrbitVector N) (ψ : (Marks) →L[ℂ] ℂ)
    (hb : ∀ᶠ n in atTop, AEStronglyMeasurable (v n) (city N) ∧
      ∀ᵐ u ∂city N, ‖(orbitValue (v n))⁻¹ • v n u‖ ≤ b)
    (hp : ∀ (G : Test) (hG : Integrable G (city N)),
      Tendsto (fun n => retainedRatio (v n) G) atTop (𝓝 (ψ (hG.toL1 G))))
    (F : ℕ → Test) (hF : ∀ n, Integrable (F n) (city N))
    (G : Test) (hG : Integrable G (city N))
    (hconv : Tendsto (fun n => (hF n).toL1 (F n)) atTop (𝓝 (hG.toL1 G))) :
    Tendsto (fun n => retainedRatio (v n) (F n)) atTop (𝓝 (ψ (hG.toL1 G))) := by
  refine moving_test_limit (b:=b) (E:=Marks) (fun n => (hF n).toL1 (F n)) (hG.toL1 G)
    (fun n => retainedRatio (v n) (F n)) (fun n => retainedRatio (v n) G)
    (ψ (hG.toL1 G)) ?_ hconv (hp G hG)
  filter_upwards [hb] with n hn
  exact retainedRatio_dist_le (v n) hn.1 hn.2 (hF n) hG

end
end Paper.Occupied
