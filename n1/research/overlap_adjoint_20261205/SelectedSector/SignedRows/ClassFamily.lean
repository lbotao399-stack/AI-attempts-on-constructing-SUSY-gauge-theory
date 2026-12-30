import SignedRows.JointPrice

/-! Keep the additional reserve on every class while summing arbitrary finite sets of the dependent pairs of words and class vectors. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω K Y : Type} {α s b h : ℝ} {I : Type} {n : I → ℕ} [Fintype K] [Fintype Y] [LinearOrder Y]
  (A : Paths Ω α K Y) (C : Paths Ω α K K) (key : ∀ i, Fin (n i) ↪ K)
  {a : Ω → I → ℂ} {B₀ : ℝ}

def classTerm (h : ℝ) (a : Ω → I → ℂ) (u : Σ i, Fin (n i) → ℕ) (y : Finset Y) (x : Ω) :=
  a x u.1 * wordLayer A C (key u.1) x u.2 h y

variable (ha : 0 ≤ α) (c : squareRows C.price b) (hh : 0 < h) (o : A.cap s)
    (price : ∀ x (v : Finset I), ∑ i ∈ v, ‖a x i‖ *
      ((1-Real.exp (-(1:ℝ)/4))⁻¹ * (Real.sqrt (1+b^2)*(1+h*s)) / h)^(n i) ≤ B₀)

include ha c hh o price in
theorem classes_finite (x : Ω) (v : Finset (Σ i, Fin (n i) → ℕ)) :
    (∑ u ∈ v, ∑ y, reserve u.2 * ‖classTerm A C key h a u y x‖) ≤ B₀ := by
  obtain ⟨sm,cost⟩ := joint_price A key hh o _ (fun i => norm_nonneg (a x i)) (price x)
  refine (Finset.sum_le_sum ?_).trans ((sm.sum_le_tsum v (fun u _ =>
    mul_nonneg (norm_nonneg _) (classPrice_nn _ _ hh _))).trans cost)
  intro u _
  simp only [classTerm, norm_mul, mul_left_comm (reserve u.2)]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (classPrice_bound A C key ha c hh u (fun _ => x)) (norm_nonneg _)

include ha c hh o price in
theorem classes_plain (x : Ω) (v : Finset (Σ i, Fin (n i) → ℕ)) :
    (∑ u ∈ v, ∑ y, ‖classTerm A C key h a u y x‖) ≤ B₀ :=
  (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun _ _ =>
    le_mul_of_one_le_left (norm_nonneg _) (reserve_ge u.2)).trans
      (classes_finite A C key ha c hh o price x v)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.classTerm
#print axioms XuGap.SignedRows.classes_finite
#print axioms XuGap.SignedRows.classes_plain
