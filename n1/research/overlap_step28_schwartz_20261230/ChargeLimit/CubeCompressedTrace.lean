import ChargeLimit.CubeOutput
import ChargeLimit.CubeProject

/-! The projector on the eight output coordinates is left
multiplication, so it commutes with every input normalization. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def traceProjector (c : Bool) : Matrix Output Output ℂ :=
  Matrix.of fun p q => (1/4:ℂ) * (gamma p.1 * gamma q.1) (idx c p.2) (idx c q.2)

theorem Rows.trace_eq (h : Rows c A) :
    traceProjector c * pack c A = pack c (project A) := by
  ext ⟨μ,a⟩ ⟨d,b⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,pack_apply,project,Matrix.smul_apply,
    smul_eq_mul,contracted,Matrix.mul_sum,Matrix.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [traceProjector,of_apply,pack_apply,mul_assoc,← Finset.mul_sum]
  rw [← Matrix.mul_assoc,short_sum (h.chiral _ _ _)]

theorem trace_S (c : Bool) : traceProjector c * pack c (S c) = 0 := by
  rw [(S_current c).rows.trace_eq,project_S,map_zero]

theorem trace_T (c : Bool) : traceProjector c * pack c (T c) = pack c (T c) := by
  rw [(T_current c).rows.trace_eq,project_T]

lemma project_rows (h : Rows c A) : Rows c (project A) := by
  constructor
  · intro μ r
    simp [project,contracted,h.zero]
  · intro μ r s
    simp only [project,contracted,h.skew _ r s,mul_neg,Finset.sum_neg_distrib,smul_neg]
  intro μ r s
  rw [project,Matrix.mul_smul,contracted,Matrix.mul_sum,Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← Matrix.mul_assoc (gamma μ),← Matrix.mul_assoc,proj_even,Matrix.mul_assoc,h.chiral,
    Matrix.mul_assoc]

end ChargeLimit.Cube
