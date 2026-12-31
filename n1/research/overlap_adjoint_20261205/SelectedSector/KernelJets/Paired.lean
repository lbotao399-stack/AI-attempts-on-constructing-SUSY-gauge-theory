import KernelJets.CommonScale

/-! Uniform product estimates for three color entries and for the two components of each Lie row. The signed raw sums are still evaluated in full. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {u : E} {D P L T : ℝ}
open ActualSixPhysicalRows851 ActualEnergyOccurrence851
variable {F B C K : Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
    {U : E → Rows F B C K}
variable (r : Physical N u D P T U)

include r in
theorem base_cost {f : E → ℝ} (q : priced N u D (P*T^2) f) :
    priced N u (speed D + speed D) ((capacity P*T)^2) f := by
  have hp := zero_le_one.trans r.size
  have ht := zero_le_one.trans r.position
  have a := r.rate
  refine relax q a (by unfold speed; linarith) (by positivity) ?_
  rw [mul_pow]
  have h : capacity P ≤ capacity P^2 := by
    simpa using pow_le_pow_right₀ (cap_one r.size) (show 1 ≤ 2 by decide)
  exact mul_le_mul_of_nonneg_right ((cap_le r.size).trans h) (sq_nonneg T)

theorem pair_cost {f g : E → ℝ}
    (hf : priced N u (speed D) (capacity P*T) f)
    (hg : priced N u (speed D) (capacity P*T) g) :
    priced N u (speed D + speed D) ((capacity P*T)^2) (fun w => f w*g w) := by
  rw [sq]
  exact multiply hf hg

theorem raw_relax {f : E → ℝ} {a : ℝ} (ha : a ≤ 10)
    (p : priced N u (speed D + speed D) (a*(capacity P*T)^2) f)
    (hd : 0 ≤ D) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2) f := by
  exact relax p (add_nonneg (speed_nn hd) (speed_nn hd)) le_rfl
    ((norm_nonneg (f u)).trans (by simpa using p.2 0 (Nat.zero_le _)))
    ((mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans_eq (by ring))

include r in
theorem fine_cost (p : F) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2) (fun w => fineEnergy (U w) p) := by
  have a := base_cost r (r.first p)
  have b := pairs _ (fun i j => pair_cost
    (second_cost r (r.pull (.inl (p,i,j)))) (first_cost r (r.fine (p,i,j))))
  have c := half (pairs _ (fun i j => square (second_cost r (r.pull (.inl (p,i,j))))))
  have h := sum_two (minus a b) c
  apply raw_relax (a := 10) le_rfl _ r.rate
  convert! h using 1
  ring

include r in
theorem noise_cost (p : B) :
    priced N u (speed D + speed D) (10 * (capacity P)^2 * T^2) (fun w => noiseEnergy (U w) p) := by
  have a := base_cost r (r.second p)
  have b := triples _ (fun i => pair_cost
    (second_cost r (r.pull (.inr (p,i)))) (first_cost r (r.noise (p,i))))
  have c := half (triples _ (fun i => square (second_cost r (r.pull (.inr (p,i))))))
  have h := sum_two (minus a b) c
  refine raw_relax (a := 11/2) (by norm_num) ?_ r.rate
  convert! h using 1
  ring

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.base_cost
#print axioms XuGap.KernelJets.pair_cost
#print axioms XuGap.KernelJets.raw_relax
#print axioms XuGap.KernelJets.fine_cost
#print axioms XuGap.KernelJets.noise_cost
