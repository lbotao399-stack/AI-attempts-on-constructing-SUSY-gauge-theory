import ExactContacts.Axis

/-!
# The first crossed return is a local Gram square

For distinct axes, the noncrossing pair of two-step paths has diagonal
return 1/4. The crossed pair loses exactly half the squared norm of
the commutator row. This is a real, pointwise, one-color identity.
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2SpinReality
namespace ExactContacts

variable {n : ℕ} [NeZero n]

theorem noncrossing (hn : 4 ≤ n) (U : Config n) {μ ν : Fin 4} (d : μ ≠ ν)
    {i j : Slot n} (h : i.1 = j.1) :
    (wilsonDiff U μ * wilsonDiff U ν * (wilsonDiff U ν * wilsonDiff U μ)) i j =
      (1/4 : ℂ) * (1 : Op n) i j := by
  have e := remove_double hn U ν (a := [μ]) (b := [μ]) (by simp [Ne.symm d])
    (by simp [Ne.symm d]) h
  simp only [List.singleton_append] at e
  simp only [spinDiffs, List.foldr_cons, List.foldr_nil, mul_one] at e
  rw [mul_assoc, e, double_step hn U μ μ h, if_pos rfl]
  ring

theorem cross_transpose (U : Config n) (μ ν : Fin 4) (i : Slot n) :
    (wilsonDiff U ν * wilsonDiff U μ * (wilsonDiff U ν * wilsonDiff U μ)) i i =
      (wilsonDiff U μ * wilsonDiff U ν * (wilsonDiff U μ * wilsonDiff U ν)) i i := by
  rw [← Matrix.transpose_apply (wilsonDiff U ν * wilsonDiff U μ *
    (wilsonDiff U ν * wilsonDiff U μ)) i i]
  simp only [Matrix.transpose_mul, diff_transpose, neg_mul_neg]

/-- The loss in one diagonal entry, with no sum over colors. -/
def loss (U : Config n) (μ ν : Fin 4) (i : Slot n) : ℝ :=
  (∑ j, ‖curl U μ ν i j‖ ^ 2) / 2

theorem loss_nonneg (U : Config n) (μ ν : Fin 4) (i : Slot n) :
    0 ≤ loss U μ ν i := by
  unfold loss
  positivity

theorem loss_zero (U : Config n) (μ ν : Fin 4) (i : Slot n) :
    loss U μ ν i = 0 ↔ ∀ j, curl U μ ν i j = 0 := by
  simp only [loss, div_eq_zero_iff, show (2 : ℝ) ≠ 0 by norm_num, or_false,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _),
    Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero]

theorem loss_gram (U : Config n) (μ ν : Fin 4) (i : Slot n) :
    (curl U μ ν * star (curl U μ ν)) i i = (2 : ℂ) * loss U μ ν i := by
  unfold loss
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem crossed (hn : 4 ≤ n) (U : Config n) {μ ν : Fin 4} (d : μ ≠ ν) (i : Slot n) :
    spinDiffs U [μ,ν,μ,ν] i i = (1/4 : ℂ) - loss U μ ν i := by
  have g := loss_gram U μ ν i
  rw [curl_star, mul_neg, Matrix.neg_apply, curl, sub_mul, mul_sub, mul_sub,
    Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
    noncrossing hn U d (i := i) (j := i) rfl,
    noncrossing hn U (Ne.symm d) (i := i) (j := i) rfl,
    cross_transpose U μ ν i, Matrix.one_apply_eq] at g
  simp only [spinDiffs, List.foldr_cons, List.foldr_nil, mul_one]
  rw [← mul_assoc (wilsonDiff U μ) (wilsonDiff U ν)]
  linear_combination (norm := ring) -g / 2

theorem loss_le {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0)
    (μ ν : Fin 4) (i : Slot n) : loss U μ ν i ≤ 1/3200 := by
  have v := (entry_le (curl U μ ν * star (curl U μ ν)) i i).trans (norm_mul_le ..)
  rw [loss_gram, norm_mul, Complex.norm_real, Real.norm_of_nonneg (loss_nonneg ..), norm_star,
    show ‖(2:ℂ)‖ = 2 by norm_num] at v
  have e := mul_self_le_mul_self (norm_nonneg _) (curl_bound h μ ν)
  linarith

theorem crossed_contact (hn : 4 ≤ n) (U : Config n) {μ ν : Fin 4} (d : μ ≠ ν)
    (x : Site n) (α β : Fin 4) (i : Fin 3) :
    kernel U [μ,ν] [ν,μ] (x,α,i) (x,β,i) =
      ((1/4 : ℂ) - loss U μ ν (x,α,i)) * chargeSpin α β := by
  rw [kernel_entry]
  simp only [List.length_cons, List.length_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, crossed hn U d]
  norm_num

end ExactContacts
