import WindowJets.Identity

/-! The first factor is the true difference of compressed Gram entries. Each term contributes exactly one factor of the small input scale. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

variable {G I : Type} [Fintype G] [Fintype I] (e : I ↪ G)
    {A R S : Matrix G G ℝ}

variable [DecidableEq I] (M : E → Matrix I I ℝ)
  (pos : ∀ w, (M w).PosDef) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
  (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i j, 0 ≤ R i j)
  (m : ∀ i j, marked K u t D (A (e i) (e j)) (fun w => M w i j))
  (r : ∀ i j, ‖(M u)⁻¹ i j‖ ≤ R (e i) (e j))

include ht hd ha hr in
theorem inner (i j : I)
    (c : ∀ l, marked (K+1) u t D (A (e i) (e l)) (fun w => M w i l))
    (p : ∀ l, priced K u B (R (e l) (e j)) (fun w => (M w)⁻¹ l j))
    (d : ∀ l, ContDiff ℝ (K+1 : ℕ) (fun w => (M w)⁻¹ l j))
    (hb : 0 ≤ B) :
    priced (K+1) u (D+B) (t*((A*R) (e i) (e j)))
      (fun w => ((M u - M w) * (M w)⁻¹) i j) := by
  have v (l) : priced (K+1) u (D+B) (t*(A (e i) (e l)*R (e l) (e j)))
      (fun w => (M u i l - M w i l) * (M w)⁻¹ l j) := by
    rw [← mul_assoc]
    exact vanishing (centered (c l) ht) (sub_self _) (p l) (d l) hb
  simp only [Matrix.mul_apply,Matrix.sub_apply]
  exact finite _ v ht (add_nonneg hd hb) (fun _ => mul_nonneg (ha _ _) (hr _ _))
    (restricted e ha hr (e i) (e j))

include ht hd hr ha in
theorem outer (i j : I)
    (r : ∀ l, ‖(M u)⁻¹ i l‖ ≤ R (e i) (e l))
    (p : ∀ l, priced K u D (t*A (e l) (e j))
      (fun w => ((M u - M w) * (M w)⁻¹) l j)) :
    priced K u D (t*((R*A) (e i) (e j)))
      (fun w => ((M u)⁻¹ * ((M u - M w) * (M w)⁻¹)) i j) := by
  exact finite _ (fun l => scalar _ (r l) (p l)) ht hd
    (fun _ => mul_nonneg (hr _ _) (ha _ _)) (restricted e hr ha (e i) (e j))

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.inner
#print axioms XuGap.WindowJets.outer
