import WindowJets.Affine

/-! One nonnegative majorant for every principal inverse. Only a common full-space matrix is convolved, regardless of how many distinct domains occur. -/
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

def envelope (R A : Matrix G G ℝ) : ℕ → Matrix G G ℝ
  | 0 => R
  | k+1 => R + R * (A * envelope R A k)

theorem mul_nn (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i j, 0 ≤ R i j) (i j : G) :
    0 ≤ (A*R) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (ha i l) (hr l j)

theorem env_nn (hr : ∀ i j, 0 ≤ R i j) (ha : ∀ i j, 0 ≤ A i j)
    (k : ℕ) (i j : G) : 0 ≤ envelope R A k i j := by
  induction k generalizing i j with
  | zero => exact hr i j
  | succ k ih =>
    rw [envelope,Matrix.add_apply]
    exact add_nonneg (hr i j) (mul_nn hr (mul_nn ha ih) i j)

theorem restrict_sum (z : G → ℝ) (h : ∀ i, 0 ≤ z i) :
    (∑ l, z (e l)) ≤ ∑ j, z j := by
  classical
  exact (Finset.sum_image (s := Finset.univ) (f := z)
    (g := e) e.injective.injOn).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h i))

theorem restricted (ha : ∀ i j, 0 ≤ A i j) (hr : ∀ i j, 0 ≤ R i j) (i j : G) :
    (∑ l, A i (e l)*R (e l) j) ≤ (A*R) i j := by
  rw [Matrix.mul_apply]
  exact restrict_sum e (fun l => A i l*R l j) (fun l => mul_nonneg (ha _ _) (hr _ _))

theorem finite {a : I → ℝ} (f : I → E → ℝ)
    (h : ∀ i, priced K u D (t*a i) (f i)) (ht : 0 ≤ t) (hd : 0 ≤ D)
    (ha : ∀ i, 0 ≤ a i) (b : (∑ i, a i) ≤ P) :
    priced K u D (t*P) (fun w => ∑ i, f i w) := by
  have p := KernelJets.finite f _ h
  rw [← Finset.mul_sum] at p
  exact KernelJets.relax p hd le_rfl (mul_nonneg ht (Finset.sum_nonneg fun _ _ => ha _))
    (mul_le_mul_of_nonneg_left b ht)

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.envelope
#print axioms XuGap.WindowJets.mul_nn
#print axioms XuGap.WindowJets.env_nn
#print axioms XuGap.WindowJets.restrict_sum
#print axioms XuGap.WindowJets.restricted
#print axioms XuGap.WindowJets.finite
