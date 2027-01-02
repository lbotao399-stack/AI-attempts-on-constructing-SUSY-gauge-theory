import TargetLocalWard.Shape

/-! Only the oscillation on the patch enters. Outside it the compensator can agree with the direction itself. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ : Chart N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Set (Edge N)} {f : GaugeField N → Y}
def flatten (P : Set (Edge N)) (u : Frame N) (c : Fin 3 → Fin 4 → ℝ) : Frame N := by
  classical
  exact fun a e => if e ∈ P then c a e.2 else u a e

theorem flatten_grad (hl : Lifted P) (u : Frame N) (c : Fin 3 → Fin 4 → ℝ) :
    OnGradient P (flatten P u c) :=
  on_lift hl c fun a e he => by simp [flatten,he]

theorem flatten_bound {u : Frame N} {c : Fin 3 → Fin 4 → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ a, ∀ e ∈ P, ‖u a e - c a e.2‖ ≤ r) :
    ‖u - flatten P u c‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun a =>
    (pi_norm_le_iff_of_nonneg hr).mpr fun e => ?_
  by_cases he : e ∈ P
  · simpa only [Pi.sub_apply,flatten,if_pos he] using hc a e he
  · simpa [flatten,he] using hr

theorem local_bound (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 2 (readField ρ f) 0)
    (hl : Lifted P) {u v : Frame N} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {c d : Fin 3 → Fin 4 → ℝ} (hc : ∀ a, ∀ e ∈ P, ‖u a e - c a e.2‖ ≤ r)
    (hd' : ∀ a, ∀ e ∈ P, ‖v a e - d a e.2‖ ≤ s) :
    ‖hess (readField ρ f) u v‖ ≤ ‖hess (readField ρ f)‖ * r * s := by
  refine (after_removal h hd u v (flatten_grad hl u c) (flatten_grad hl v d)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (flatten_bound hr hc) (norm_nonneg (hess (readField ρ f))))
    (flatten_bound hs hd') (norm_nonneg (v - flatten P v d)) (mul_nonneg (norm_nonneg (hess (readField ρ f))) hr)

theorem local_based {o : Lattice N} (h : BasedLaw ρ P o f)
    (hd : DifferentiableAt ℝ (readField ρ f) 0) (hl : Lifted P)
    {u : Frame N} {r : ℝ} (hr : 0 ≤ r) {c : Fin 3 → Fin 4 → ℝ}
    (hc : ∀ a, ∀ e ∈ P, ‖u a e - c a e.2‖ ≤ r) :
    ‖fderiv ℝ (readField ρ f) 0 u‖ ≤ ‖fderiv ℝ (readField ρ f) 0‖ * r :=
  (based_remove h hd u (flatten_grad hl u c)).trans
    (mul_le_mul_of_nonneg_left (flatten_bound hr hc) (norm_nonneg _))

end
end TargetLocalWard

#print axioms TargetLocalWard.flatten
#print axioms TargetLocalWard.flatten_grad
#print axioms TargetLocalWard.flatten_bound
#print axioms TargetLocalWard.local_bound
#print axioms TargetLocalWard.local_based
