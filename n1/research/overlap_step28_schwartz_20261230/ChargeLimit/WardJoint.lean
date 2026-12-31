import ChargeLimit.WardEdge

/-! The contact-free joint reading of the *actual* breaking.
The factors a^(4k+3) and 4/β leave one divided difference
in the target's (k+1)-point normalization. -/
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

def failureAt (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (Z : MatrixZ) (R : Coefficients)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (g : Points (k+1) → ℂ) :=
  (4/β:ℂ) * (a:ℂ)^(4*k+3) *
    ∑ x : Fin k → Lattice N, defect β hc α (coupled Z R) (letters Z l x) (probe a g j x)

def failure (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (Z : MatrixZ) (R : Coefficients)
    (α : Fin 4) (l : Fin k → Paper.Field) (g : Points (k+1) → ℂ) :=
  failureAt N a β hc Z R α (Fin.last k) l g

def edgeTable (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ)
    (j : Fin (k+1)) (m : Fin (k+1) → Paper.Field) (g : Points (k+1) → ℂ) (μ : Fin 4) :=
  (a:ℂ)^(4*k+3) * jump N a β c Z j m g μ

theorem joint (N : ℕ+) (a : ℝ) (hb : β ≠ 0) (hc : IsCutoff c) (hz : Graded Z)
    (R : Coefficients) (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (hg : TimeOrdered g) :
    failureAt N a β hc Z R α j l g =
      ∑ μ, ∑ b, signedRow j l R μ α b * edgeTable N a β c Z j (place j b l) g μ := by
  have he (x : Fin k → Lattice N) := disjoint hz (coupled_admissible N Z R) β hc α l
    (probe_zero hg a j x)
  have hb' : (β:ℂ) ≠ 0 := by exact_mod_cast hb
  rw [failureAt]
  simp_rw [he]
  rw [← Finset.mul_sum,mul_comm (4/β:ℂ),mul_assoc,← mul_assoc (4/β:ℂ),
    show (4/β:ℂ) * -(β/4:ℂ) = -1 by field_simp,
    neg_one_mul,flux_jump N β hc hz]
  simp only [edgeTable,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end ChargeLimit.LatticeWard
