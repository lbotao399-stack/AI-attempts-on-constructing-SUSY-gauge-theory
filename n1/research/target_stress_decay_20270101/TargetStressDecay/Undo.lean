import TargetStressDecay.InverseTest

/-! Two-sided inverse of the smeared heat map on a sharp window. Its norm is bounded by exp(s(E+1)). -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
  {κ : ℝ → GoT.Test}
local notation "Op" => H →L[ℂ] H

structure Inverts (P S J : Op) : Prop where
  up : P * J = J
  down : J * P = J
  first : S * J = P
  last : J * S = P

theorem smears (f g : GoT.Test) : smear U f * smear U g = smear U g * smear U f := by
  ext v
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← smear_conv,conv_comm,smear_conv]

def back (s E : ℝ) (p : 0 < s) : Op :=
  smear U (cutoff_inverse p E).choose_spec.choose * band U E

theorem back_commutes (s E : ℝ) (p : 0 < s) (f : GoT.Test) :
    back U s E p * smear U f = smear U f * back U s E p := by
  unfold back
  rw [mul_assoc, smear_commutes,← mul_assoc,smears,mul_assoc]

theorem inverts (sp : U.SpectrumIn forwardCone) (hκ : Recon.IsHeat κ)
    {s E : ℝ} (p : 0 < s) (q : 0 < E) :
    Inverts (band U E) (Recon.heat U κ s) (back U s E p) := by
  let f := (cutoff_inverse p E).choose
  let g := (cutoff_inverse p E).choose_spec.choose
  have h := (cutoff_inverse p E).choose_spec.choose_spec
  have i := (windows U).left _ _ q le_rfl
  have l : Recon.heat U κ s * back U s E p = band U E := by
    unfold Recon.heat back
    rw [← mul_assoc,smears]
    ext v
    change smear U g (smear U (κ s) (band U E v)) = _
    rw [← smear_conv,Recon.smear_eq_of_cone U sp _ f (inverse_symbol hκ p h.2.1)]
    exact smear_low_eq_self U isClosed_forwardCone (Set.Subset.refl _) sp (mem U E v) f h.1
  refine ⟨?_,?_,l,(back_commutes U s E p (κ s)).trans l⟩
  · unfold back
    rw [← mul_assoc,smear_commutes,mul_assoc,i]
  · unfold back
    rw [mul_assoc,i]

theorem back_norm (sp : U.SpectrumIn forwardCone) {s E : ℝ} (p : 0 < s) (q : 0 < E) :
    ‖back U s E p‖ ≤ Real.exp (s*(E+1)) := by
  let g := (cutoff_inverse p E).choose_spec.choose
  have h := (cutoff_inverse p E).choose_spec.choose_spec.2.2
  apply (norm_cut_right (X := smear U g) ((windows U).bound _ q)).trans
  exact (smear U g).opNorm_le_bound (Real.exp_pos _).le
    (Proof.SymbolBound H U _ isClosed_forwardCone sp g _ (fun x _ => h x))

end
end TargetStressDecay

#print axioms TargetStressDecay.Inverts
#print axioms TargetStressDecay.smears
#print axioms TargetStressDecay.back
#print axioms TargetStressDecay.back_commutes
#print axioms TargetStressDecay.inverts
#print axioms TargetStressDecay.back_norm
