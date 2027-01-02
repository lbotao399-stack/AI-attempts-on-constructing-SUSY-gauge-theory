import TargetThinGluino.Rows

/-! Right insertion of a row. The raw response cancels C without using an inverse of the overlap. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

def test (C B : Matrix n n ℂ) (Y : Grass (n ⊕ n)) : Grass (n ⊕ n) →ₗ[ℂ] ℂ :=
  (read C B).comp (LinearMap.mulLeft ℂ Y)

def left (p : n) : Grass (n ⊕ n) := gen (Sum.inl p)
def raw (p : n) : Grass (n ⊕ n) := gen (Sum.inr p)

theorem aux_test (a : Cᵀ = -C) (s : C * C = -1) (B : Matrix n n ℂ)
    (Y : Grass (n ⊕ n)) (i : n) :
    test C B Y (left i) = row C (fun r => read C B (deriv (Sum.inl r) Y)) i :=
  gaussian_parts a s Y i

theorem slope_test (C : Matrix n n ℂ) (b : Bᵀ = -B)
    (Y : Grass (n ⊕ n)) (i : n) :
    test C B Y (row B raw i) = read C B (deriv (Sum.inr i) Y) := by
  have h := parts C B (Sum.inr i) Y
  rw [raw_slope C b, mul_neg, map_neg, neg_inj] at h
  exact h

theorem raw_test (s : C * C = -1) (b : (C * D)ᵀ = -(C * D))
    (Y : Grass (n ⊕ n)) (i : n) :
    test C (C * D) Y (row D raw i) =
      -row C (fun r => read C (C * D) (deriv (Sum.inr r) Y)) i := by
  have e : D = (-C) * (C * D) := by rw [← Matrix.mul_assoc, neg_mul, s, neg_neg, one_mul]
  suffices ∀ A, A = D → test C (C * D) Y (row A raw i) =
      -row C (fun r => read C (C * D) (deriv (Sum.inr r) Y)) i from this D rfl
  intro A h
  rw [h, show row D raw i = row (-C * (C * D)) raw i by exact congrArg (fun Q => row Q raw i) e,
    row_mul, row_map, row_neg]
  simp only [slope_test C b]

end
end TargetThinGluino

#print axioms TargetThinGluino.test
#print axioms TargetThinGluino.left
#print axioms TargetThinGluino.raw
#print axioms TargetThinGluino.aux_test
#print axioms TargetThinGluino.slope_test
#print axioms TargetThinGluino.raw_test
