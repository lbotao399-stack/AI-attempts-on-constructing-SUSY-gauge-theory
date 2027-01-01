import TargetStressDecay.Windows

/-! Uniform spectral cut estimates pass through matrix-element limits. No norm convergence of the regulated commutators is assumed. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H
open scoped InnerProductSpace

def Weak {ι : Type*} (l : Filter ι) (Y : ι → Op) (T : Op) : Prop :=
  ∀ v w : H, Tendsto (fun i => ⟪w,Y i v⟫_ℂ) l (𝓝 ⟪w,T v⟫_ℂ)

theorem weak_bound {ι : Type*} {l : Filter ι} [l.NeBot]
    {Y : ι → Op} {T : Op} {C : ℝ} (p : 0 ≤ C) (h : Weak l Y T)
    (u : ∀ᶠ i in l, ‖Y i‖ ≤ C) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound p
  intro v
  have d : ‖⟪T v,T v⟫_ℂ‖ ≤ ‖T v‖ * (C * ‖v‖) := by
    apply le_of_tendsto (h v (T v)).norm
    filter_upwards [u] with i hi
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((Y i).le_opNorm v).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))
      (norm_nonneg _))
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
    (norm_nonneg _), sq] at d
  rcases (norm_nonneg (T v)).eq_or_lt with b|b
  · rw [← b]; positivity
  exact le_of_mul_le_mul_left d b

theorem partial_bound {X : Type*} [SeminormedAddCommGroup X]
    {Y : ℕ → X} {b : ℕ → ℝ} {A : ℝ} (a : ‖Y 0‖ ≤ A)
    (s : ∀ j, ‖Y (j+1) - Y j‖ ≤ b j) (t : Summable b) (n : ℕ) :
    ‖Y n‖ ≤ A + ∑' j, b j := by
  have q : ∀ j, 0 ≤ b j := fun j => (norm_nonneg _).trans (s j)
  have z : ∀ j, ‖Y j‖ ≤ A + ∑ k ∈ Finset.range j, b k := by
    intro j
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Finset.sum_range_succ,← add_assoc]
      calc
        _ = ‖Y j + (Y (j+1)-Y j)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add ih (s j))
  exact (z n).trans (add_le_add_right (t.sum_le_tsum (Finset.range n) (fun j _ => q j)) _)

end
end TargetStressDecay

#print axioms TargetStressDecay.Weak
#print axioms TargetStressDecay.weak_bound
#print axioms TargetStressDecay.partial_bound
