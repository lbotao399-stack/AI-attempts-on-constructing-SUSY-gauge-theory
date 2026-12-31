import ChargeLimit.CubeScales

/-! Contract a coefficient matrix against vectors in any complex
module, including the actual exterior algebra of gluino variables. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}
variable {E : Type} [AddCommGroup E] [Module ℂ E]

def act {I J : Type} [Fintype J] (C : Matrix I J ℂ) (x : J → E) (i : I) :=
  ∑ j, C i j • x j

theorem act_mul {I J K : Type} [Fintype J] [Fintype K]
    (C : Matrix I J ℂ) (D : Matrix J K ℂ) (x : K → E) :
    act C (act D x) = act (C * D) x := by
  funext i
  simp only [act,Matrix.mul_apply,Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]

theorem act_linear {I J : Type} [Fintype J] (C D : Matrix I J ℂ) (x : J → E)
    (z y : ℂ) (i : I) :
    act (z • C + y • D) x i = z • act C x i + y • act D x i := by
  simp only [act,Matrix.add_apply,add_smul,Matrix.smul_apply,smul_eq_mul,mul_smul,
    Finset.smul_sum,Finset.sum_add_distrib]

lemma full_combo (c : Bool) (z y : ℂ) :
    full c (combo c z y) = z • full c (S c) + y • full c (T c) := by
  simp only [full,combo,map_add,map_smul,smul_add]
  rw [smul_comm (2:ℂ) z,smul_comm (2:ℂ) y]

lemma Equivariant.full_combo_mul {Z : Normalizer} (h : Equivariant Z) (c : Bool) (z y : ℂ) :
    full c (combo c z y) * Z =
      full c (combo c (z*scaleS c Z) (y*scaleT c Z)) := by
  rw [full_combo,full_combo,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul]
  have hs : full c (S c) * Z = scaleS c Z • full c (S c) := by
    rw [full,Matrix.smul_mul,h.first,smul_comm]
  have ht : full c (T c) * Z = scaleT c Z • full c (T c) := by
    rw [full,Matrix.smul_mul,h.second,smul_comm]
  rw [hs,ht,mul_smul,mul_smul]

end ChargeLimit.Cube
