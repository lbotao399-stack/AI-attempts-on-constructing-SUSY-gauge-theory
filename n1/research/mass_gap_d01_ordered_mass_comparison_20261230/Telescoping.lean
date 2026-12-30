import OrderedMass.Hybrid

/-! A perturbation bound that needs only proper ordered subwords. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {n : ℕ} [NeZero n] {β m : ℝ}
variable {A : Mark → Config n → Obs n} {e : Mark → ℂ}
variable {K d : ℝ}

def price (k : ℕ) (K d : ℝ) : ℝ := K * ((1+d)^k - 1)

theorem price_step (k : ℕ) (K d : ℝ) :
    price k K d + d * (price k K d + K) = price (k+1) K d := by
  simp only [price, pow_succ]
  ring

theorem price_le {i j : ℕ} (hK : 0 ≤ K) (hd : 0 ≤ d) (hij : i ≤ j) :
    price i K d ≤ price j K d :=
  mul_le_mul_of_nonneg_left (sub_le_sub (pow_le_pow_right₀ (le_add_of_nonneg_right hd) hij) le_rfl) hK

theorem perturb (β m : ℝ) (hA : ∀ p, A p ∈ Good n) (hd : 0 ≤ d)
    (e : Mark → ℂ) (v u : Word)
    (hv : ∀ t : Word, t.Sublist v → t.length < v.length → ‖baseWord β m A (u ++ t)‖ ≤ K)
    (he : ∀ p ∈ v, ‖e p‖ ≤ d) :
    ‖hybrid β m A e u v - baseWord β m A (u ++ v)‖ ≤ price v.length K d := by
  induction v generalizing u with
  | nil => simp only [hybrid_end, sub_self, norm_zero, price, List.length_nil, pow_zero,
      mul_zero, le_refl]
  | cons p v ih =>
    have hu : ∀ q ∈ v, ‖e q‖ ≤ d := fun _ hq => he _ (List.mem_cons_of_mem _ hq)
    have left := ih (u ++ [p]) (fun t ht hlt => by
      simpa using hv (p :: t) (ht.cons₂ p) (by simpa using hlt)) hu
    have right := ih u (fun t ht hlt =>
      hv t (ht.cons p) (by simpa using Nat.lt_succ_of_lt hlt)) hu
    have hs := hv v ((List.Sublist.refl v).cons p) (by simp)
    have h' := norm_sub_norm_le (hybrid β m A e u v) (baseWord β m A (u ++ v))
    have hr : ‖hybrid β m A e u v‖ ≤ price v.length K d + K :=
      (sub_le_iff_le_add.mp (h'.trans right)).trans (add_le_add le_rfl hs)
    rw [hybrid_head β m hA, sub_right_comm, List.length_cons, ← price_step]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simpa only [List.append_assoc, List.singleton_append] using left
    · rw [norm_mul]
      exact mul_le_mul (he p (by simp)) hr (norm_nonneg _) hd

#print axioms OrderedMass.price
#print axioms OrderedMass.price_step
#print axioms OrderedMass.price_le
#print axioms OrderedMass.perturb

end OrderedMass
end
