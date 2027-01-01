import TargetStressDecay.Limit

/-! The dyadic construction fixes the compression at every positive energy and is independent of the approximating sequence. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {R : Type*} [NormedRing R]

theorem large_cut {P : ℝ → R} (c : Cuts P) {Z : R} {x y : ℝ} (u : 0 < x) (v : x ≤ y) :
    ‖P y * Z * P y - Z‖ ≤ 2 * ‖P x * Z * P x - Z‖ := by
  have a : P y * (P x * Z * P x) * P y = P x * Z * P x := by
    rw [mul_assoc _ _ (P y),mul_assoc (P x * Z),c.left x y u v,
      ← mul_assoc,← mul_assoc (P y),c.right x y u v]
  have b := norm_cut (X := Z - P x * Z * P x) (c.bound y (u.trans_le v))
  rw [mul_sub,sub_mul,a,norm_sub_rev Z] at b
  have t := (norm_sub_le_norm_sub_add_norm_sub (P y * Z * P y) (P x * Z * P x) Z)
  exact t.trans ((add_le_add_left b _).trans_eq (two_mul _).symm)

theorem cut_tendsto {P : ℝ → R} (c : Cuts P) {Z : R} {x : ℕ → ℝ}
    (p : ∀ j, 0 < x j)
    (t : Tendsto (fun j => P (x j) * Z * P (x j)) atTop (𝓝 Z)) :
    Tendsto (fun E => P E * Z * P E) atTop (𝓝 Z) := by
  rw [Metric.tendsto_nhds] at t ⊢
  intro ε e
  obtain ⟨j,h⟩ := (t (ε/2) (by positivity)).exists
  rw [dist_eq_norm] at h
  filter_upwards [eventually_ge_atTop (x j)] with E v
  rw [dist_eq_norm]
  exact (large_cut c (p j) v).trans_lt (by linarith)

theorem all_cuts {P T : ℝ → R} {r : ℝ} {L U Z : R} (p : 0 < r)
    (cuts : Cuts P) (c : Compress P T)
    (z : Tendsto (sandwich T r L U) atTop (𝓝 Z))
    (l : ∀ x, 0 < x → P x * L = L * P x) (v : ∀ x, 0 < x → U * P x = P x * U) :
    Tendsto (fun E => L * T E * U) atTop (𝓝 Z) ∧
    ∀ E, 0 < E → P E * Z * P E = L * T E * U := by
  have d := fun x h => cut_limit p c z h (l x h) (v x h)
  refine ⟨?_,d⟩
  have t : Tendsto (fun j : ℕ => P (2^j/r) * Z * P (2^j/r)) atTop (𝓝 Z) :=
    z.congr' (Eventually.of_forall fun j => (d _ (by positivity)).symm)
  apply (cut_tendsto cuts (fun j : ℕ => by positivity : ∀ j : ℕ, 0 < (2:ℝ)^j/r) t).congr'
  filter_upwards [eventually_gt_atTop 0] with E u
  exact d E u

end
end TargetStressDecay

#print axioms TargetStressDecay.large_cut
#print axioms TargetStressDecay.cut_tendsto
#print axioms TargetStressDecay.all_cuts
