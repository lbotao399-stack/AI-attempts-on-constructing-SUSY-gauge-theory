import Guarded.Partition

/-! Apply one selector to the whole site tensor. The hard indicators and protectors remain on its raw value, and the principal uses the smooth germ only where its profile is active. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

variable {T J Seed Ω : Type}
    (blocked : Seed → Finset T) (g : Record T J)
    (inner rare : J → Ω → ℝ) (x : Ω)
    (hi : ∀ j, inner j x ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ j, rare j x ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j, rare j x ≠ 0 → inner j x = 1)
variable {M : Type} [AddCommGroup M] [Module ℝ M]
    (ok : Prop) (hard : J → Ω → ℝ) (raw smooth : M)

open Classical in
def protectedValue : M := if ok then profile g hard x • raw else 0

open Classical in
def principal : M := if remote blocked g then profile g inner x • smooth else 0

open Classical in
def companion : M :=
  if remote blocked g then protectedValue g x ok hard raw - principal blocked g inner x smooth else 0

variable (agree : remote blocked g → profile g inner x ≠ 0 →
      ok ∧ (∀ j ∈ g.guards, hard j x = 1) ∧ raw = smooth)

include agree in
theorem plateau (h : remote blocked g) (nz : profile g inner x ≠ 0) :
    protectedValue g x ok hard raw = smooth := by
  obtain ⟨test,z,eq⟩ := agree h nz
  have one : profile g hard x = 1 := Finset.prod_eq_one fun i _ => z _ (List.get_mem _ i)
  rw [protectedValue,if_pos test,one,one_smul,eq]

include agree in
theorem linear_principal :
    branch blocked g inner rare x (some none) • protectedValue g x ok hard raw =
      principal blocked g inner x smooth := by
  by_cases good : remote blocked g
  · by_cases nz : profile g inner x = 0
    · simp [branch,principal,good,nz]
    rw [plateau blocked g inner x ok hard raw smooth agree good nz]
    simp [branch,principal,good]
  · simp [branch,principal,good]

include inside agree in
theorem linear_companion :
    (∑ i, branch blocked g inner rare x (some (some i)) • protectedValue g x ok hard raw) =
      companion blocked g inner x ok hard raw smooth := by
  by_cases good : remote blocked g
  · rw [← Finset.sum_smul,companion_mass blocked g inner rare x inside good,sub_smul,one_smul,
      companion,if_pos good,← linear_principal blocked g inner rare x ok hard raw smooth agree]
    simp [branch,good]
  · simp [branch,companion,good]

include inside in
theorem split_tensor :
    (∑ b, branch blocked g inner rare x b • protectedValue g x ok hard raw) =
      protectedValue g x ok hard raw := by
  rw [← Finset.sum_smul,branch_total blocked g inner rare x inside,one_smul]

end
end XuGap.Guarded
#print axioms XuGap.Guarded.protectedValue
#print axioms XuGap.Guarded.principal
#print axioms XuGap.Guarded.companion
#print axioms XuGap.Guarded.plateau
#print axioms XuGap.Guarded.linear_principal
#print axioms XuGap.Guarded.linear_companion
#print axioms XuGap.Guarded.split_tensor
