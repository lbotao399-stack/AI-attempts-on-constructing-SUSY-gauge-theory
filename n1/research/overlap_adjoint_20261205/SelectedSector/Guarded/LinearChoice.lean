import Guarded.Tensor

/-! The actual raw, principal and telescoped companion tensors before component extraction. The same branch applies to every real-linear evaluation. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

variable {T J Seed Ω : Type}
    (blocked : Seed → Finset T) (g : Record T J)
    (inner rare : J → Ω → ℝ) (x : Ω)
    {M : Type} [AddCommGroup M] [Module ℝ M]
    (ok : Prop) (hard : J → Ω → ℝ) (raw smooth : M)
    (agree : remote blocked g → profile g inner x ≠ 0 →
      ok ∧ (∀ j ∈ g.guards, hard j x = 1) ∧ raw = smooth)

open Classical in
def tensor (p : branches g) : M :=
  match p with
  | none => if remote blocked g then 0 else protectedValue g x ok hard raw
  | some none => principal blocked g inner x smooth
  | some (some i) => telescopeAt g rare x i • companion blocked g inner x ok hard raw smooth

include agree in
theorem tensor_eq (p : branches g) :
    tensor blocked g inner rare x ok hard raw smooth p =
      branch blocked g inner rare x p • protectedValue g x ok hard raw := by
  rcases p with _|(_|i)
  · by_cases ok' : remote blocked g <;> simp [tensor,branch,ok']
  · exact (linear_principal blocked g inner rare x ok hard raw smooth agree).symm
  · by_cases good : remote blocked g
    · rw [tensor,companion,if_pos good,
        ← linear_principal blocked g inner rare x ok hard raw smooth agree]
      simp only [branch,if_pos good]
      rw [mul_comm (1-_) _,mul_smul,sub_smul,one_smul]
    · simp [tensor,companion,branch,good]

include agree in
theorem extract (p : branches g) (ev : M →ₗ[ℝ] ℂ) :
    ev (tensor blocked g inner rare x ok hard raw smooth p) =
      branch blocked g inner rare x p • ev (protectedValue g x ok hard raw) := by
  rw [tensor_eq blocked g inner rare x ok hard raw smooth agree,map_smul]

end
end XuGap.Guarded
#print axioms XuGap.Guarded.tensor
#print axioms XuGap.Guarded.tensor_eq
#print axioms XuGap.Guarded.extract
