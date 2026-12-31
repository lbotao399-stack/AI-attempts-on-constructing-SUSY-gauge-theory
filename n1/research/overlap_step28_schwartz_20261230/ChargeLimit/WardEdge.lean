import ChargeLimit.WardRow

/-! Express the flux via forward differences at any slot,
including the exact periodic wrap. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
variable {J : Current N}
open Ordered Filter
open scoped SchwartzMap Topology
variable {a : ℝ} {g : 𝓢(Points (k+1),ℂ)} {L : Regulators}

def jump (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ)
    (j : Fin (k+1)) (m : Fin (k+1) → Paper.Field) (g : Points (k+1) → ℂ) (μ : Fin 4) :=
  ∑ y : Fin (k+1) → Lattice N, edge a g j μ y * expectation β c (letters Z m y)

lemma edge_sum (β : ℝ) (hc : IsCutoff c) (hz : Graded Z) (R : Coefficients) (j : Fin (k+1))
    (l : Fin k → Paper.Field) (a : ℝ) (g : Points (k+1) → ℂ) (μ α : Fin 4)
    (x : Fin k → Lattice N) :
    -(∑ p, drop (probe a g j x) μ p * pair β c (letters Z l x) (coupled Z R p μ α)) =
      ∑ b, signedRow j l R μ α b * ∑ p, edge a g j μ (place j p x) *
        expectation β c (letters Z (place j b l) (place j p x)) := by
  simp only [pair_coupled β hc hz R j,Finset.mul_sum,edge_place]
  rw [← Finset.sum_neg_distrib]
  simp only [← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem flux_jump (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (hz : Graded Z) (R : Coefficients) (j : Fin (k+1))
    (l : Fin k → Paper.Field) (a : ℝ) (g : Points (k+1) → ℂ) (α : Fin 4) :
    -(∑ x : Fin k → Lattice N, flux β c α (coupled Z R) (letters Z l x) (probe a g j x)) =
      ∑ μ, ∑ b, signedRow j l R μ α b * jump N a β c Z j (place j b l) g μ := by
  unfold flux
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_neg_distrib]
  simp only [edge_sum β hc hz]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [jump,sum_place j,Finset.mul_sum]

end ChargeLimit.LatticeWard
