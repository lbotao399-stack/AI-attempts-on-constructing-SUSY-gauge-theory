import TargetStressDecay.Polynomial

/-! Recover the given heat representative. This part needs no commutator estimate. Both energy cutoffs may be removed in operator norm. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
  {κ : ℝ → GoT.Test}
local notation "Op" => H →L[ℂ] H

omit [CompleteSpace H] in
theorem split_heat {F : ℝ → Op} (h : Recon.PointForm U κ F) {r : ℝ} (p : 0 < r) :
    F r = Recon.heat U κ (r/2) * F (r/2) * Recon.heat U κ (r/2) := by
  ext v
  have u : 0 < r/2 := by positivity
  exact (congrArg (fun s => F s v) (add_halves r).symm).trans (h.heat _ _ u u v).symm

theorem projection_error (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ℝ → Op} (h : Recon.PointForm U κ F) {r E : ℝ} (p : 0 < r) (q : 0 < E) :
    ‖F r - band U E * F r * band U E‖ ≤
      2 * Real.exp (-(r/2*E)) * ‖F (r/2)‖ := by
  have t : 0 < r/2 := by positivity
  have a := factors U sp g t le_rfl le_rfl
  have l := a.aboveLeft E q
  have u := a.aboveRight E q
  rw [← a.commLeft E q] at l
  rw [← a.commRight E q] at u
  let S := Recon.heat U κ (r/2)
  let P := band U E
  let M := F (r/2)
  have x := (norm_cut_right (X := (S-P*S) * M) a.right).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _)))
  have y := (norm_cut_left (X := M * (S-S*P))
    ((norm_cut_left (X := S) ((windows U).bound _ q)).trans a.left)).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left u (norm_nonneg _)))
  rw [split_heat U h p]
  change ‖S * M * S - P * (S * M * S) * P‖ ≤ _
  rw [show S * M * S - P * (S * M * S) * P =
    (S-P*S) * M * S + P*S * (M * (S-S*P)) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add x y).trans_eq (by unfold M; ring))

theorem recovery (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ℝ → Op} (h : Recon.PointForm U κ F) {r : ℝ} (p : 0 < r) :
    Tendsto (fun E => Recon.heat U κ r * slice U F E * Recon.heat U κ r) atTop (𝓝 (F r)) := by
  have v := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((tendsto_id (x := (atTop : Filter ℝ))).const_mul_atTop (by positivity : 0 < r/2)))
  have w : Tendsto (fun E : ℝ => 2 * Real.exp (-(r/2*E)) * ‖F (r/2)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,mul_zero,zero_mul] using
      (v.const_mul (2:ℝ)).mul_const ‖F (r/2)‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ w
  filter_upwards [eventually_gt_atTop 0] with E q
  rw [heated U sp g h p q,norm_sub_rev]
  exact projection_error U sp g h p q

theorem identity (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ℝ → Op} (h : Recon.PointForm U κ F) {r : ℝ} (p : 0 < r) :
    insertion (slice U F) (Recon.heat U κ r) (Recon.heat U κ r) = F r :=
  (recovery U sp g h p).limUnder_eq

end
end TargetStressDecay

#print axioms TargetStressDecay.split_heat
#print axioms TargetStressDecay.projection_error
#print axioms TargetStressDecay.recovery
#print axioms TargetStressDecay.identity
