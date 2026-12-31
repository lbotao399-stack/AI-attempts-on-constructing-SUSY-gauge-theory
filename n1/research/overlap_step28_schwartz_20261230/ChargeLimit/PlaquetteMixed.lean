import ChargeLimit.PlaquetteExpansion
import ChargeLimit.PlaquetteCongruence

/-! Finite equality for arbitrary chiral combinations in the rows
of the actual renormalization matrix. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

open Ordered
open scoped SchwartzMap

variable {ι : Type} {s : Bool} {Z : MatrixZ} {out : ι → Paper.Field}

def coefficient (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ) (s : Bool)
    (out : ι → Paper.Field) : Matrix ι ι ℂ :=
  (a:ℂ)^4 • transported N β c s (rows Z s out)

lemma expansion_entry (hc : IsCutoff c) (hw : IndexWindow N c) (a β : ℝ) (s : Bool)
    (t : Mode × Mode) (f : 𝓢(Points 2,ℂ)) :
    latticeCorrelation (N:=N) a β c 1 (expansion s t) f =
      (a:ℂ)^4 * chiralize s (block N β c) t.1 t.2 *
      Cubes.quadrature N a (Cubes.diagonal f) := by
  have h := scaled hc hw (same_spin s t.1.2 t.2.2) a β 1 t.1.1 t.2.1 f
  rw [one_smul,response,Matrix.of_apply,one_pow,one_mul, mul_assoc ((a:ℂ)^4)] at h
  exact h

theorem mixed_formula (hc : IsCutoff c) (hw : IndexWindow N c) (a β : ℝ)
    {i j : ι} (hi : Chiral Z (out i) s) (hj : Chiral Z (out j) s) (f : 𝓢(Points 2,ℂ)) :
    latticeCorrelation (N:=N) a β c Z ![out i,out j] f =
      coefficient N a β c Z s out i j * Cubes.quadrature N a (Cubes.diagonal f) := by
  rw [correlation_expansion hc hi hj,coefficient,Matrix.smul_apply,smul_eq_mul,
    transported_apply,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [expansion_entry hc hw]
  simp only [rows,Matrix.of_apply,factors]
  ring

end ChargeLimit.Plaquette
