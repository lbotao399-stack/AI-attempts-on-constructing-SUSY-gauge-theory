import WeightedWindows.Travel

/-! The vanishing difference permits one fewer derivative on the moving inverse. Move that factor to the left endpoint of the difference. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

open WindowJets WickJets Matrix
open scoped ContDiff
open Filter Topology

variable {G I : Type} {τ : G → ℝ} {Z A R L : Matrix G G ℝ}
    {K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {t D B P Q : ℝ} {f g : E → ℝ}
variable [Fintype G] [Fintype I] [DecidableEq I] (e : I ↪ G) (M : E → Matrix I I ℝ)
    (s : Travel N τ Z) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i j, 0 ≤ R i j)
    (pos : ∀ w, (M w).PosDef)
    (m : ∀ i j, marked K u t (D*τ (e i)) (A (e i) (e j)) (fun w => M w i j))
    (r : ∀ i j, ‖(M u)⁻¹ i j‖ ≤ R (e i) (e j))

include s ht hd ha hr in
theorem difference (i j : I) (limit : K ≤ N)
    (c : ∀ l, marked (K+1) u t (D*τ (e i)) (A (e i) (e l)) (fun w => M w i l))
    (p : ∀ l, priced K u (B*τ (e l)) (R (e l) (e j)) (fun w => (M w)⁻¹ l j))
    (d : ∀ l, ContDiff ℝ (K+1 : ℕ) (fun w => (M w)⁻¹ l j))
    (hb : 0 ≤ B) :
    priced (K+1) u ((D+B)*τ (e i)) (t*((pay Z A*R) (e i) (e j)))
      (fun w => ((M u - M w) * (M w)⁻¹) i j) := by
  have v (l) : priced (K+1) u ((D+B)*τ (e i)) (t*(pay Z A (e i) (e l)*R (e l) (e j)))
      (fun w => (M u i l - M w i l) * (M w)⁻¹ l j) := by
    have b := s.source hb limit (e i) (e l) (p l)
    have a := vanishing (centered (c l) ht) (sub_self _) b (d l) (mul_nonneg hb (s.nn _))
    rw [add_mul]
    rw [show t*(pay Z A (e i) (e l)*R (e l) (e j)) =
        t*A (e i) (e l)*(Z (e i) (e l)*R (e l) (e j)) by unfold pay; ring]
    exact a
  simp only [Matrix.mul_apply,Matrix.sub_apply]
  exact WindowJets.finite _ v ht (mul_nonneg (add_nonneg hd hb) (s.nn _))
    (fun _ => mul_nonneg (s.paid ha _ _) (hr _ _))
    (restricted e (s.paid ha) hr (e i) (e j))

include s ht hd ha hr in
theorem outside (i j : I) (limit : K ≤ N)
    (a : ∀ l, ‖(M u)⁻¹ i l‖ ≤ R (e i) (e l))
    (p : ∀ l, priced K u (D*τ (e l)) (t*A (e l) (e j))
      (fun w => ((M u - M w) * (M w)⁻¹) l j)) :
    priced K u (D*τ (e i)) (t*((pay Z R*A) (e i) (e j)))
      (fun w => ((M u)⁻¹ * ((M u - M w) * (M w)⁻¹)) i j) := by
  have v (l) : priced K u (D*τ (e i)) (t*(pay Z R (e i) (e l)*A (e l) (e j)))
      (fun w => (M u)⁻¹ i l * ((M u - M w) * (M w)⁻¹) l j) := by
    have b := s.source hd limit (e i) (e l) (WindowJets.scalar _ (a l) (p l))
    rw [mul_left_comm _ t,← mul_assoc (Z _ _)] at b
    exact b
  exact WindowJets.finite _ v ht (mul_nonneg hd (s.nn _))
    (fun _ => mul_nonneg (s.paid hr _ _) (ha _ _))
    (restricted e (s.paid hr) ha (e i) (e j))

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.difference
#print axioms XuGap.WeightedWindows.outside
