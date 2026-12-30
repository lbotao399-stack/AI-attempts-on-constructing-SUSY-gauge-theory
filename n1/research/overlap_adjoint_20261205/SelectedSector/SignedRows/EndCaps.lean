import SignedRows.RestoreScale

/-! The original source weight is one on fine slots and the square of the blocking length on coarse slots. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω F G J : Type} [Fintype F] [Fintype G] [Fintype J] {α c R : ℝ}
  {l : F → ℝ} {r : G → ℝ} {t : J → ℝ} {X : Paths Ω α (F ⊕ G) J}

variable {a b : ℝ} {A : Paths Ω α F G}

omit [Fintype F] in
theorem end_cap (z : ∀ i, ∑ j, A.price i j * b ≤ c*a) (p : 0 < b) :
    A.cap (c*a/b) := by
  intro i
  rw [le_div_iff₀ p,Paths.row,Finset.sum_mul]
  exact z i

theorem fine_to_coarse (z : weighted A.price (fun _ => 1) (fun _ => R^4) (c*R))
    (p : 0 < R) : A.cap (c/R^3) ∧ A.transpose.cap (c*R^5) := by
  have u : c*R*1/R^4 = c/R^3 := by field_simp
  have v : c*R*R^4/1 = c*R^5 := by ring
  rw [← u, ← v]
  exact ⟨end_cap z.row (pow_pos p _),end_cap (A := A.transpose) z.col one_pos⟩

theorem coarse_to_fine (z : weighted A.price (fun _ => R^4) (fun _ => 1) (c*R))
    (p : 0 < R) : A.cap (c*R^5) ∧ A.transpose.cap (c/R^3) := by
  have u := fine_to_coarse (A := A.transpose) z.flip p
  exact ⟨u.2,u.1⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.end_cap
#print axioms XuGap.SignedRows.fine_to_coarse
#print axioms XuGap.SignedRows.coarse_to_fine
