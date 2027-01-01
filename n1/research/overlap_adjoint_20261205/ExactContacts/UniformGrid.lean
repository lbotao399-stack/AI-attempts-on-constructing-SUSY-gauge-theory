import ExactContacts.BudgetRatio

/-!
# Uniform exponential accuracy over the entire separated complex test domain
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}

theorem uniform_grid (p : 0 < q) (j : q ≤ 1/2) :
    ∃ K : ℕ, 0 < K ∧ ∀ {P : Programme} {X : Xi.Auxiliary P} {F G : GoT.Test},
    ExactContacts.Marked.Profiles X.d F G → F ≠ 0 → G ≠ 0 →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    ∀ l d : ℕ, K*((X.size N)^4+l) ≤ d →
    ∀ f g : GoT.Test, SepP X.d [f,g] →
      ‖finitePair X i N f g d - X.pair i N f g‖ ≤
        4*q^((X.size N)^4+l)*(sizeBound f g * ‖X.pair i N F G‖) := by
  obtain ⟨C,c,B,a⟩ := Radial.p_ratio
  obtain ⟨D,u,y⟩ := Radial.pair_ratio
  let H := (96*96:ℝ)*D
  have w : 1 ≤ H := one_le_mul_of_one_le_of_one_le (by norm_num) u
  have vc := zero_lt_one.trans_le c
  obtain ⟨z,v,h⟩ := allocate p (j.trans (by norm_num)) (one_le_mul_of_one_le_of_one_le c w)
  obtain ⟨K,k,t⟩ := finite_grid z v
  refine ⟨K,k,?_⟩
  intro P X F G r x₁ x₂
  filter_upwards [(size_tends X).eventually (eventually_ge_atTop B),y r x₁ x₂] with N m b
  intro i e g₀ l d g₁ f g s
  have X₀ := (le_max_right _ _).trans (a (X.lattice N) m _ (P.tr.β_nonneg i N) g₀)
  have X₁ := (le_max_right _ _).trans (b i e g₀)
  let V := (X.size N)^4
  let ε := (q/(C*H))^(V+l)
  have J : q^(V+l) ≤ 1/2 :=
    (pow_le_of_le_one p.le (by linarith) (Nat.ne_of_gt
      (Nat.add_pos_left (show 0 < V from pow_pos (NeZero.pos _) _) _))).trans j
  have L : (C^V*ε)*H^V ≤ q^(V+l) := by
    rw [mul_right_comm,←mul_pow]
    exact h V l
  have z₀ : 0 ≤ ε := pow_nonneg z.le _
  have U := (le_mul_of_one_le_right (mul_nonneg (pow_nonneg vc.le V) z₀)
    (one_le_pow₀ w)).trans (L.trans J)
  obtain ⟨z₁,z₂⟩ := t (X.lattice N) (P.tr.β i N) l d g₁
  apply (budget_change c z₀ U X₀ z₁ z₂ s e).trans
  have R := budget_ratio e r X₁ f g
  have M := mul_nonneg (size_nonneg f g) (norm_nonneg (X.pair i N F G))
  apply (mul_le_mul_of_nonneg_left R (by positivity : 0 ≤ 4*(C^V*ε))).trans
  exact le_trans (le_of_eq (by unfold H at L; ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L (by norm_num : (0:ℝ) ≤ 4)) M)

end ExactContacts.Sampling
