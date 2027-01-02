import OrderedBound.Align

/-! Inductive source step. The determinant is a phase, the exposed coefficient has the first row norm, and each remaining row and the compressed matrix contract. -/
namespace XuGap.OrderedBound
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N k r : ℕ} (h : k + r*2 = N)
    (A : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (f : Fin (k+1) → Fin (N+1) → ℂ)

def Bound (N : ℕ) :=
  ∀ {k r : ℕ}, k + r*2 = N → ∀ (A : Matrix (Fin N) (Fin N) ℂ)
    (f : Fin k → Fin N → ℂ), ‖A‖ ≤ 1 → ‖orderedWord N k A f‖ ≤ ∏ j, length (f j)

theorem tail (T : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (e : Tᴴ*T=1) :
    ∏ j, length (rest (rotate f T) j) ≤ ∏ j : Fin k, length (f j.succ) := by
  refine Finset.prod_le_prod (fun _ _ => positive _) fun j _ => ?_
  refine (short (rotate f T j.succ)).trans ?_
  exact (right (f j.succ) T).trans (mul_le_of_le_one_left (positive _) (isometry T e))

theorem sourced (ih : Bound N) (g : k+1+r*2=N+1) (ha : ‖A‖ ≤ 1) :
    ‖orderedWord (N+1) (k+1) A f‖ ≤ ∏ j, length (f j) := by
  obtain ⟨T,e,z,u⟩ := align (f 0) 0
  have hm := congrArg norm (congruence g A f T)
  rw [norm_mul,phase T e,one_mul] at hm
  have d : k+r*2=N := by omega
  rw [← hm,pivot d _ _ z,norm_mul,Fin.prod_univ_succ]
  change ‖(f 0 ᵥ* T) 0‖ * _ ≤ _
  rw [u]
  refine mul_le_mul_of_nonneg_left ?_ (positive _)
  exact (ih d _ _ (compress _ Fin.succ (Fin.succ_injective N) (rotated T e A ha))).trans
    (tail f T e)

end

/-! Close the empty word without estimating a permutation sum term by term. The factor from summing the unit two-source bounds cancels the divisor ratio. -/
section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N r : ℕ} (h : 0+(r+1)*2=N) (A : Matrix (Fin N) (Fin N) ℂ)

theorem product_two (i : Fin N) (ha : ‖A‖ ≤ 1) :
    ∏ j, length (two A i j) ≤ 1 := by
  rw [Fin.prod_univ_two]
  change length (Pi.single i (1:ℂ)) * length (A i) ≤ 1
  rw [single,one_mul]
  exact (row_bound A i).trans ha

theorem average {n : ℕ} (g : 0+(r+1)*2=n+1) (ih : Bound n)
    (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (f : Fin 0 → Fin (n+1) → ℂ) (ha : ‖M‖ ≤ 1) :
    ‖orderedWord (n+1) 0 M f‖ ≤ 1 := by
  have a := norm_sum_le (Finset.univ : Finset (Fin (n+1)))
    (fun i => orderedWord (n+1) 2 M (two M i))
  have u := a.trans (Finset.sum_le_sum fun i _ =>
    (sourced M (two M i) ih (less g) ha).trans (product_two M i ha))
  rw [trace g M f,norm_mul,Complex.norm_natCast,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at u
  exact le_of_mul_le_mul_left u (by positivity)

end

/-! An arbitrary ordered Berezin coefficient of a contraction is bounded by the product of Euclidean source norms, for all dimensions, repetitions, degrees and singular matrices. -/
section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N k r : ℕ} (h : k + r*2 = N)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ)

theorem induction_bound (n : ℕ) : Bound n := by
  induction n with
  | zero =>
    intro k r g M u _
    have hk : k=0 := by omega
    subst k
    simp [orderedWord]
  | succ n ih =>
    intro k r g M u b
    cases k with
    | succ k => exact sourced M u ih g b
    | zero =>
      cases r with
      | zero => omega
      | succ r =>
        simpa only [Finset.univ_eq_empty,Finset.prod_empty] using average g ih M u b

theorem bound (ha : ‖A‖ ≤ 1) :
    ‖orderedWord N k A f‖ ≤ ∏ j, length (f j) := by
  by_cases e : k≤N ∧ (N-k)%2=0
  · exact induction_bound N (r:=(N-k)/2) (by omega) A f ha
  refine le_trans (b:=0) ?_ (Finset.prod_nonneg fun _ _ => positive _)
  by_cases hn : N=0
  · have hk : k≠0 := by omega
    simp [orderedWord,hn,hk]
  simp [orderedWord,hn,e]

end

end
end XuGap.OrderedBound
#print axioms XuGap.OrderedBound.Bound
#print axioms XuGap.OrderedBound.tail
#print axioms XuGap.OrderedBound.sourced
#print axioms XuGap.OrderedBound.product_two
#print axioms XuGap.OrderedBound.average
#print axioms XuGap.OrderedBound.induction_bound
#print axioms XuGap.OrderedBound.bound
