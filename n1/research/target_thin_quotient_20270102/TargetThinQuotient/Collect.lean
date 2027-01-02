import TargetThinQuotient.Local

/-! Control the class of the full cell sum on the same quotient. The comparison is prior to the quotient and only involves the supplied thin fields, null equations and lower readings. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology
variable {I J I₁ I₂ B E : Type} [Fintype I] [Fintype J] [Fintype I₁] [Fintype I₂]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [SeminormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Submodule ℂ E} {v : I → B} {u : I₁ → B} {n : I₂ → B}
  {K P D δ κ : ℝ}
theorem collect (c : cost (Sum.elim u n) K) (k : 0 ≤ K)
    (p : 0 ≤ κ) (d : 0 ≤ δ) (s : K * δ ≤ 1/2)
    (T : J → B →ₗ[ℂ] E) (z : J → E) {x : E}
    (e : x - ∑ j, z j ∈ S)
    (h : ∀ j, comparison S u n (T j) (z j) δ κ P D) :
    ‖S.mkQ x‖ ≤ (Fintype.card J : ℝ) * ((1 + 2 * K * P) * κ * D) := by
  have eq : S.mkQ x = S.mkQ (∑ j, z j) := (Submodule.Quotient.eq _).mpr e
  rw [eq,map_sum]
  refine cells c k p d s (fun j => projectMap S (T j))
    (fun j => S.mkQ (z j)) (fun j => frame (h j) p) ?_
  intro j
  obtain ⟨y,g,b⟩ := (h j).2.2
  refine ⟨y,g,?_⟩
  have t := modulo_bound b
  rw [map_sub] at t
  exact t

def price (M w P : ℝ) := P * M ^ (-(w+1) + 8/100)
def gain (M w A P : ℝ) := P * A * M ^ (w-4+1/100)

theorem scaled_cells (c : cost (Sum.elim u n) K) (k : 0 ≤ K)
    {M A w : ℝ} (m : 0 < M) (a : 0 ≤ A) (p : 1 ≤ P)
    (d : 0 ≤ δ) (s : K * δ ≤ 1/2) (hc : (Fintype.card J : ℝ) ≤ A * M ^ (4 : ℝ))
    (T : J → B →ₗ[ℂ] E) (z : J → E) {x : E}
    (e : x - ∑ j, z j ∈ S)
    (h : ∀ j, comparison S u n (T j) (z j) δ (price M w P) P (gain M w A P)) :
    ‖S.mkQ x‖ ≤ (A ^ 2 * (1 + 2 * K)) * (P ^ 3 * M ^ (-(91/100 : ℝ))) := by
  have pn : 0 ≤ P := zero_le_one.trans p
  have b : 0 ≤ price M w P := by unfold price; positivity
  exact (collect c k b d s T z e h).trans (rate_bound m a k p hc w)

end
end TargetThinQuotient

#print axioms TargetThinQuotient.collect
#print axioms TargetThinQuotient.price
#print axioms TargetThinQuotient.gain
#print axioms TargetThinQuotient.scaled_cells
