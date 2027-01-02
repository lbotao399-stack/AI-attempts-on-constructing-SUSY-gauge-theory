import TargetThinQuotient.Collect

/-! An arbitrary finite set of cells at one interior level. All of the readings use one lower span, one family of coefficient vectors and one target. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology
variable {I J I₁ I₂ B E : Type} [Fintype I] [Fintype J] [Fintype I₁] [Fintype I₂]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Submodule ℂ E} {v : I → B} {u : I₁ → B} {n : I₂ → B}
  {K P D δ κ : ℝ}
variable {X M err : ℕ → ℝ} {C A w η : ℝ} {a : I₁ → B} {x : E}
def level (S : Submodule ℂ E) (x : E) (u : I₁ → B) (n : I₂ → B)
    (w A M P δ : ℝ) : Prop :=
  ∃ (m : ℕ) (T : Fin m → B →ₗ[ℂ] E) (z : Fin m → E),
    (m : ℝ) ≤ A * M ^ (4 : ℝ) ∧ x - ∑ j, z j ∈ S ∧
    ∀ j, comparison S u n (T j) (z j) δ (price M w P) P (gain M w A P)

theorem level_bound (c : cost (Sum.elim u n) K) (k : 0 ≤ K)
    {R : ℝ} (m : 1 ≤ R) (a : 0 ≤ A) (p : 1 ≤ P)
    (d : 0 ≤ δ) (s : K * δ ≤ 1/2)
    (h : level S x u n w A R P δ) (b : P ^ 3 ≤ R ^ η) :
    ‖S.mkQ x‖ ≤ (A ^ 2 * (1 + 2 * K)) * R ^ (η - 91/100) := by
  obtain ⟨l,T,z,hc,e,r⟩ := h
  have t := scaled_cells c k (zero_lt_one.trans_le m) a p d s
    (by simpa only [Fintype.card_fin] using hc) T z e r
  refine t.trans ?_
  rw [sub_eq_add_neg,Real.rpow_add (zero_lt_one.trans_le m)]
  gcongr

end
end TargetThinQuotient

#print axioms TargetThinQuotient.level
#print axioms TargetThinQuotient.level_bound
