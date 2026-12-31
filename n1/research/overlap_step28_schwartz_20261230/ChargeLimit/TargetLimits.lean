import ChargeLimit.Forms

/-! Both charge limits on the original domain of a target sector. The
conjugate charge limit follows from the exact field and charge adjoints. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit.Physical.FromTarget
variable {T : QuantumTheory}

theorem conservation (a : Supersymmetry T) : conserved T a.z a.y := a.conserved

lemma direct_limit (a : Supersymmetry T) (α : Fin 2) :
    Represents (direct (conservation a) α).J (a.Q α) :=
  fun v h u => a.charge α h h.property u v

lemma opposite_limit (W₀ : SectorBase T) (a : Supersymmetry T) (α : Fin 2) :
    Represents (opposite (kinBase W₀) (conservation a) α).J (a.Qstar α) := by
  intro v h u
  have ht := a.charge α h h.property v u
  rw [← a.adjoint] at ht
  have hs := (continuous_star.tendsto _).comp ht
  simp only [Function.comp_def,Complex.star_def,inner_conj_symm] at hs
  apply hs.congr'
  refine Eventually.of_forall fun n => ?_
  exact (current_adj (kinBase W₀) a.z a.y 3 (Fin.castAdd 2 α) (h n)).symm _ _

end ChargeLimit.Physical.FromTarget
