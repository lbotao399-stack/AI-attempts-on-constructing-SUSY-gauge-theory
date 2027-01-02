import TargetLocalWard.PatchNorm
import TargetLocalWard.Orders

/-! Quantitative Ward cancellation after the actual deterministic pullback. The approximating constants may depend on the incoming argument. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+} {ρ : Chart N}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {P : Set (Edge N)} {f : GaugeField N → Y}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Oscillation (P : Set (Edge N)) (T : E →L[ℝ] Frame N) (s : ℝ) : Prop :=
  ∀ u, ∃ c : Fin 3 → Fin 4 → ℝ, ∀ a, ∀ e ∈ P, ‖T u a e - c a e.2‖ ≤ s * ‖u‖

theorem at_two (F : Frame N → Y) (v : Fin 2 → Frame N) :
    iteratedFDeriv ℝ 2 F 0 v = hess F (v 0) (v 1) := by
  rw [iteratedFDeriv_succ_apply_right,iteratedFDeriv_one_apply]
  rfl

theorem quadratic (h : PatchLaw ρ P f) (hl : Lifted P)
    (hd : ContDiffAt ℝ 6 (readField ρ f) 0) {T : E →L[ℝ] Frame N}
    {s : ℝ} (hs : 0 ≤ s) (ho : Oscillation P T s) :
    ‖iteratedFDeriv ℝ 2 (readField ρ f ∘ T) 0‖ ≤ ‖hess (readField ρ f)‖ * s ^ 2 := by
  rw [linear_jet T (by simpa) (by decide),map_zero]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  obtain ⟨c,hc⟩ := ho (v 0)
  obtain ⟨d,hv⟩ := ho (v 1)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,at_two,Fin.prod_univ_two]
  refine (local_bound h (hd.of_le (by norm_num)) hl
    (mul_nonneg hs (norm_nonneg _)) (mul_nonneg hs (norm_nonneg _)) hc hv).trans ?_
  exact le_of_eq (by ring)

theorem zero_slope (h : PatchLaw ρ P f) (hd : ContDiffAt ℝ 6 (readField ρ f) 0)
    (T : E →L[ℝ] Frame N) : ‖iteratedFDeriv ℝ 1 (readField ρ f ∘ T) 0‖ = 0 := by
  have ht := hd.differentiableAt (by norm_num)
  rw [norm_iteratedFDeriv_one,fderiv_comp _ (by simpa) T.differentiableAt,
    map_zero,first_zero h ht]
  simp

end
end TargetLocalWard

#print axioms TargetLocalWard.Oscillation
#print axioms TargetLocalWard.at_two
#print axioms TargetLocalWard.quadratic
#print axioms TargetLocalWard.zero_slope
