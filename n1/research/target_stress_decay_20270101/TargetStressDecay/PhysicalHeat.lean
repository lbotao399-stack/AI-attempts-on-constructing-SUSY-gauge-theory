import TargetStressDecay.Tail
import Recon.Proof.HeatSymm

/-! The original smear giving exp(-rH) supplies both factors. The large projection may be removed at every fixed heat time. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
  {κ : ℝ → GoT.Test}
local notation "Op" => H →L[ℂ] H

theorem factors (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {r s t : ℝ} (p : 0 < r) (l : r ≤ s) (u : r ≤ t) :
    Factors (band U) r (Recon.heat U κ s) (Recon.heat U κ t) := by
  have v := p.trans_le l
  have w := p.trans_le u
  refine ⟨⟨heat_bound U sp g v,heat_bound U sp g w,?_,?_⟩,
    fun x _ => smear_commutes U _ x,fun x _ => (smear_commutes U _ x).symm⟩
  · intro E a
    unfold Recon.heat
    rw [← smear_commutes]
    exact (heat_tail U sp g v E).trans
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right l a.le)))
  · intro E a
    exact (heat_tail U sp g w E).trans
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right u a.le)))

attribute [local instance] complete

theorem remove_cut (sp : U.SpectrumIn forwardCone) (Z : Op) (v : H) :
    Tendsto (fun E => (band U E * Z * band U E) v) atTop (𝓝 (Z v)) := by
  have s : Tendsto (fun E => band U E (Z (band U E v)) - band U E (Z v)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have t := (Z.continuous.tendsto v).comp (band_strong U sp v)
    apply squeeze_zero (fun _ => norm_nonneg _) _
      (tendsto_iff_norm_sub_tendsto_zero.mp t)
    intro E
    rw [← map_sub]
    exact (U.low E).norm_starProjection_apply_le _
  simpa only [zero_add, sub_add_cancel, mul_apply_eq_comp] using s.add (band_strong U sp (Z v))

end
end TargetStressDecay

#print axioms TargetStressDecay.factors
#print axioms TargetStressDecay.remove_cut
