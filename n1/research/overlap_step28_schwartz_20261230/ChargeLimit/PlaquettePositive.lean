import ChargeLimit.PlaquetteGram
import ChargeLimit.PlaquetteWitness

/-! There are no null directions in the real space of all canonically
oriented, site-dependent field-strength insertions at finite cutoff. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

theorem positive (N : ℕ+) (β : ℝ) (hc : IsCutoff c) : (gram N β c).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hermitian _ _ _,fun v hv => ?_⟩
  rw [quadratic β hc]
  exact power_strict β hc hv

theorem nonsingular (N : ℕ+) (β : ℝ) (hc : IsCutoff c) : 0 < (gram N β c).det :=
  (positive N β hc).det_pos

lemma card (N : ℕ+) : Fintype.card (Square N) = 6*N.val^4 := by
  rw [Fintype.card_prod,Haar.six]
  simp [Paper.Lattice,ZMod.card,mul_comm]

theorem full_rank (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    (gram N β c).rank = 6*N.val^4 := by
  rw [← card]
  exact Matrix.rank_of_isUnit _ (positive N β hc).isUnit

end ChargeLimit.Plaquette
