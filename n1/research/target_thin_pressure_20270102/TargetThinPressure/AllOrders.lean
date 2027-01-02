import TargetThinPressure.Empty

/-! At every pair in the original order, vary the strength of the exact two-point difference. This removes the inflation factor before the next induction step. -/

namespace TargetThinPressure
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C D R : Matrix ι ι ℂ}

theorem probe_even {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ × Bool ≃ ι)
    (hr : C.map star = C) (hs : Cᵀ = -C) (h₂ : C * C = -1)
    (hc : pfaffian e C ≠ 0) (hd : Dᵀ = -D) (hi : R * D = 1)
    {t : ℝ} (ht : 0 ≤ t) (hR : ∀ k, ‖vec (t • R) k‖ ≤ 1)
    (k : ℕ) (P : List ι) (hp : P.length = 2*k)
    (ha : Aᵀ = -A) {b : ι → ℝ} (hb : ∀ i, 1 ≤ b i)
    (he : ∀ i, ‖vec (A * R) i‖ ≤ b i) :
    ‖probe A P‖ * t ^ k ≤ Real.sqrt (∏ i, b i) * ‖probe D []‖ := by
  induction k generalizing P A b with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by simpa using hp : P.length = 0),pow_zero,mul_one]
    exact probe_empty e hr hs h₂ hc hd hi ha hb he
  | succ k ih =>
    match P with
    | [] => simp only [List.length_nil] at hp; omega
    | [i] => simp only [List.length_cons,List.length_nil] at hp; omega
    | i :: j :: Q =>
      have len : Q.length = 2*k := by simp only [List.length_cons] at hp; omega
      apply remove_slack (by positivity)
      intro u hu
      rw [pow_succ', ← mul_assoc (1+u)]
      have step := two_probes A Q i j (mul_nonneg hu.le ht) (pow_nonneg ht k)
        (L := (1+u) * Real.sqrt (∏ a, b a) * ‖probe D []‖)
      have cost : ∀ z : ℂ, ‖z‖ = u * t →
          ‖probe (A + edge i j z) Q‖ * t ^ k ≤ (1+u) * Real.sqrt (∏ a, b a) * ‖probe D []‖ := by
        intro z hz
        have r := ih Q len (A := A + edge i j z)
          (by rw [transpose_add,ha,edge_skew,neg_add])
          (b := double b i j u) (grow_ge (grow_ge hb hu.le i) hu.le j)
          (bump hb he ht hz hR i j hu.le)
        rw [prod_double, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by positivity : 0 ≤ 1+u)] at r
        exact r
      convert step cost using 1
      ring

end
end TargetThinPressure

#print axioms TargetThinPressure.probe_even
