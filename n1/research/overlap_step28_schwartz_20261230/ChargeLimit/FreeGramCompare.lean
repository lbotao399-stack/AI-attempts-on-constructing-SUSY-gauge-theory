import ChargeLimit.FreeGramProduct

/-! The normalized clover comparison and the unnormalized pair in Step 25 differ by exactly two scalar factors. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {g : Test} {p : Space × Space}
open LatticeWard (pair expect_combo expect_scale readable Observable)
open ChargeLimit.Finite Contact
variable {N : ℕ+} {a β : ℝ} {c : SU2 → ℝ} {Z : Normalizer}
variable {f : Test} {α : Fin 4} {w : ℂ}

def unnormalized (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ)
    (w w' : ℂ) (g : Test) (α : Fin 4) :=
  pair (N:=N) β c (insertion a w' (reflect g) (mirrorRow (unitSpin α)))
    (insertion a w g (word (unitSpin α)))

def result (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : Normalizer) (g : Test) (α : Fin 4) :=
  test (table N a β c Z g) (unitSpin α) (unitSpin α)

theorem compare_eq (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (hz : Equivariant Z)
    {w' : ℂ} (hw : w ≠ 0) (hw' : w' ≠ 0) (g : Test) (α : Fin 4) :
    result N a β c Z g α =
      coeff a w' (scaleT (side α) Z) * coeff a w (scaleT (!side α) Z) *
        unnormalized N a β c w w' g α := by
  rw [result,test_pair N a β hc]
  have h₁ := funext (pull_row a hw' (reflect g) _ _ (mirror_normalize (E:=Grassmann N) hz α))
  have h₂ := funext (pull_row a hw g _ _ (normalize (E:=Grassmann N) hz α))
  rw [h₁,h₂,pair_scale]
  rfl

lemma unnormalized_eq (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ)
    (w w' : ℂ) (g : Test) (α : Fin 4) :
    unnormalized N a β c w w' g α =
      pair (N:=N) β c
        (fun U => (w')⁻¹ • ∑ x : Lattice N,
          reflect g (position a x) • (parity α • strength x (mate α) U))
        (fun U => w⁻¹ • ∑ x : Lattice N, g (position a x) • strength x α U) := by
  unfold unnormalized insertion sumRow
  simp only [strength,contractRow,mirror_unit,mul_smul,Finset.smul_sum]

end ChargeLimit.FreeGram
