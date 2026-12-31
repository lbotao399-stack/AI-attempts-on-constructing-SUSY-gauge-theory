import ChargeLimit.CubeTrace
import ChargeLimit.CubeRank

/-! The gamma-trace projector on the vector-spinor output separates
the two equivariant maps. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def project (A : Kernel) : Kernel := fun μ r s =>
  (1/4:ℂ) • (gamma μ * contracted A r s)

lemma gamma_wedge (c : Bool) (μ r s : Fin 4) :
    gamma μ * wedge (!c) r s = T c μ r s := by
  rw [← gamma_T c μ,cancel]

theorem project_S (c : Bool) : project (S c) = 0 := by
  funext μ r s
  simp [project,contracted_S]

theorem project_T (c : Bool) : project (T c) = T c := by
  funext μ r s
  rw [project,contracted_T,Matrix.mul_smul,gamma_wedge,smul_smul]
  norm_num

theorem project_project (A : Kernel) : project (project A) = project A := by
  have he (r s : Fin 4) : contracted (project A) r s = contracted A r s := by
    conv_lhs =>
      rw [contracted]
      simp only [project,Matrix.mul_smul,cancel,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
    norm_num
  funext μ r s
  rw [project,he]
  rfl

lemma project_add (A B : Kernel) : project (A+B) = project A + project B := by
  funext μ r s
  simp only [project,contracted,Pi.add_apply,Matrix.mul_add,Finset.sum_add_distrib,smul_add]

lemma project_scale (A : Kernel) (z : ℂ) : project (z • A) = z • project A := by
  funext μ r s
  simp only [project,contracted,Pi.smul_apply,Matrix.mul_smul,← Finset.smul_sum]
  exact smul_comm _ _ _

theorem project_combo (c : Bool) (z y : ℂ) : project (combo c z y) = y • T c := by
  rw [combo,project_add,project_scale,project_scale,project_S,project_T,smul_zero,zero_add]

theorem Current.traceless (h : Current c A) (ht : project A = 0) :
    A = left c A • S c := by
  have e := h.classify
  have hy := congrArg project e
  rw [project_combo,ht] at hy
  rw [combo,(show right c A = 0 from (smul_eq_zero.mp hy).resolve_right (T_ne c)),
    zero_smul,add_zero] at e
  exact e.symm

theorem Current.pure_trace (h : Current c A) (ht : project A = A) :
    A = right c A • T c := by
  have e := congrArg project h.classify
  rw [project_combo,ht] at e
  exact e.symm

end ChargeLimit.Cube
