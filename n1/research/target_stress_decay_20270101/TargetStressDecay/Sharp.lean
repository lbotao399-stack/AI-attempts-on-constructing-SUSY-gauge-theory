import TargetStressDecay.Identity

/-! The inverse on the closed band costs exp(sE). Let the auxiliary upper endpoint decrease to E only after compressing. -/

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
theorem inverse_unique {P S J K : Op} (i : Inverts P S J) (k : K * S * P = P) :
    K * P = J := by
  calc
    _ = (K * S * P) * J := by rw [mul_assoc _ P J, i.up,mul_assoc,i.first]
    _ = J := by rw [k,i.up]

theorem remove_margin (sp : U.SpectrumIn forwardCone) (hκ : Recon.IsHeat κ)
    {s E W : ℝ} (p : 0 < s) (q : 0 < E) (gap : E < W) :
    ‖back U s E p‖ ≤ Real.exp (s*W) := by
  obtain ⟨f,g,t,l,k⟩ := cutoff_inverse_at p gap
  have z : smear U g * Recon.heat U κ s * band U E = band U E := by
    ext v
    change smear U g (smear U (κ s) (band U E v)) = _
    rw [← smear_conv,Recon.smear_eq_of_cone U sp _ f (inverse_symbol hκ p l)]
    exact smear_low_eq_self U isClosed_forwardCone (Set.Subset.refl _) sp (mem U E v) f t
  rw [← inverse_unique (inverts U sp hκ p q) z]
  exact (norm_cut_right ((windows U).bound E q)).trans
    ((smear U g).opNorm_le_bound (Real.exp_pos _).le
      (Proof.SymbolBound H U _ isClosed_forwardCone sp g _ (fun x _ => k x)))

theorem sharp (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {s E : ℝ} (p : 0 < s) (q : 0 < E) :
    ‖back U s E p‖ ≤ Real.exp (s*E) := by
  have h : Tendsto (fun x : ℝ => Real.exp (s*x)) (𝓝[>] E) (𝓝 (Real.exp (s*E))) :=
    (show Continuous (fun x : ℝ => Real.exp (s*x)) by fun_prop).continuousWithinAt
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact remove_margin U sp g p q hx

theorem observe (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ℝ → Op} (h : Recon.PointForm U κ F) {s E : ℝ} (p : 0 < s) (q : 0 < E) :
    ‖slice U F E‖ ≤ Real.exp (2*s*E) * ‖F s‖ := by
  rw [unheated U sp g h p q]
  have t := sharp U sp g p q
  have b := (norm_mul_le (back U s E p) (F s)).trans
    (mul_le_mul_of_nonneg_right t (norm_nonneg _))
  calc
    _ ≤ (Real.exp (s*E) * ‖F s‖) * Real.exp (s*E) :=
      (norm_mul_le _ _).trans (mul_le_mul b t (norm_nonneg _) ((norm_nonneg _).trans b))
    _ = _ := by rw [show 2*s*E = s*E+s*E by ring,Real.exp_add]; ring

end
end TargetStressDecay

#print axioms TargetStressDecay.inverse_unique
#print axioms TargetStressDecay.remove_margin
#print axioms TargetStressDecay.sharp
#print axioms TargetStressDecay.observe
