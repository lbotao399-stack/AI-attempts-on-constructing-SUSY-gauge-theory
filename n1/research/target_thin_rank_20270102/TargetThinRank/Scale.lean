import TargetThinRank.Convergence

/-! Normalize a connected response by one plus the size of its own spectator. The common kernel is unchanged. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}

variable {R : Type} [FiniteDimensional ℂ E]

def scaled (W : Word R → ℂ) (T : Experiment R E) : E →L[ℂ] ℂ :=
  ((↑(1 + ‖W T.spectator‖) : ℂ)⁻¹) • response T W

theorem scaled_norm (W : Word R → ℂ) (T : Experiment R E) (x : E) :
    ‖scaled W T x‖ = ‖connected W (row T x) T.spectator‖ / (1 + ‖W T.spectator‖) := by
  rw [scaled,_root_.smul_apply,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),response_apply,div_eq_mul_inv,mul_comm]

theorem reads_zero (W : Word R → ℂ) (T : I → Experiment R E) (x : E) :
    x ∈ common (fun i => scaled W (T i)) ↔
    ∀ i, applySum W (extend (row (T i) x) (T i).spectator) =
      applySum W (row (T i) x) * W (T i).spectator := by
  rw [mem_common]
  apply forall_congr'
  intro i
  have p : 0 < 1 + ‖W (T i).spectator‖ := by positivity
  rw [← norm_eq_zero,scaled_norm,div_eq_zero_iff,or_iff_left p.ne',norm_eq_zero,
    connected,sub_eq_zero]

end
end TargetThinRank

#print axioms TargetThinRank.scaled
#print axioms TargetThinRank.scaled_norm
#print axioms TargetThinRank.reads_zero
