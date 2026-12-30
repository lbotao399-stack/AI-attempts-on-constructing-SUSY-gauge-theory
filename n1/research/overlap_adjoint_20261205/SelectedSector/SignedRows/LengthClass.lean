import GroupedPaths.PathEntry

/-! Group all paths of one actual entry by the floor of their charged length. The per-slot rescaling uses half that integer at each end of a pair. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω : Type} {α : ℝ} (A : Entry Ω α)

def lengthClass (p : A.Path) : ℕ := ⌊α * A.length p⌋₊

def layer (x : Ω) (k : ℕ) : ℂ :=
  ∑' p : ↥((lengthClass A) ⁻¹' {k}), A.value x p.val

theorem layer_sum (ha : 0 ≤ α) (x : Ω) : HasSum (layer A x) (A.read x) :=
  (A.summable ha x).hasSum.tsum_fiberwise (lengthClass A)

theorem layer_bound (ha : 0 ≤ α) (x : Ω) (k : ℕ) :
    Real.exp (k:ℝ) * ‖layer A x k‖ ≤ A.total := by
  let s := (lengthClass A) ⁻¹' {k}
  have v : Summable (fun p : ↥s => A.value x p.val) := (A.summable ha x).subtype _
  have w : Summable (fun p : ↥s => A.weight p.val) := A.finite.subtype _
  have e : layer A x k = ∑' p : ↥s, A.value x p.val := rfl
  rw [e]
  refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm v.norm)
    (Real.exp_pos _).le).trans ?_
  rw [← tsum_mul_left]
  refine (Summable.tsum_le_tsum ?_ (v.norm.mul_left _) w).trans
    (Summable.tsum_subtype_le A.weight s A.weight_nn A.finite)
  intro p
  have t : lengthClass A p.val = k := p.property
  have l : (k : ℝ) ≤ α * A.length p.val := t ▸ Nat.floor_le (mul_nonneg ha (A.len _))
  exact mul_le_mul (Real.exp_le_exp.mpr l) (A.controls x p.val) (norm_nonneg _)
    (Real.exp_pos _).le

theorem layer_half (ha : 0 ≤ α) (x : Ω) (k : ℕ) :
    Real.exp ((k:ℝ)/2) * ‖layer A x k‖ ≤ A.total :=
  (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (half_le_self (Nat.cast_nonneg k)))
    (norm_nonneg _)).trans (layer_bound A ha x k)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.lengthClass
#print axioms XuGap.SignedRows.layer
#print axioms XuGap.SignedRows.layer_sum
#print axioms XuGap.SignedRows.layer_bound
#print axioms XuGap.SignedRows.layer_half
