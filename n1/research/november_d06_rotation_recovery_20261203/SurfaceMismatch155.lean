import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace D06SurfaceMismatch155

-- Four-dimensional quaternion Euclidean dot, before taking a square root.
abbrev Q4 := Fin 4 → ℝ
def dot (v w : Q4) : ℝ := ∑ i, v i * w i

theorem chord (v w : Q4) (hv : dot v v = 1) (hw : dot w w = 1) :
    dot (fun i => v i-w i) (fun i => v i-w i) = 2*(1-dot v w) := by
  unfold dot at *
  have h (i : Fin 4) :
      (v i-w i)*(v i-w i) = v i*v i + w i*w i-2*(v i*w i) := by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hw]
  ring

theorem jensenGap (v w : Q4) (r s : ℝ)
    (hr : dot v v = r^2) (hs : dot w w = s^2) :
    ((r+s)/2)^2 - dot (fun i => (v i+w i)/2) (fun i => (v i+w i)/2)
      = (r*s-dot v w)/2 := by
  unfold dot at *
  have h (i : Fin 4) :
    ((v i+w i)/2)*((v i+w i)/2) = (v i*v i + w i*w i + 2*(v i*w i))/4 := by ring
  simp_rw [h, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hr, hs]
  ring

-- Anti-alignment may have exactly zero angular Jensen gap; radial product still pays.
theorem antipodal_test : ((6+4)/2:ℝ)^2-5^2=0 ∧ (6:ℝ)*4 < 5^2 := by norm_num

-- Generic two-stage probability affinity (Hellinger coefficient), on arbitrary
-- finite complements, not assuming their distributions or normalizers agree.
theorem complementAffinity {I J : Type*} [Fintype I] [Fintype J]
    (p q : I → ℝ) (a b : I → J → ℝ) (K : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hm : ∑ i, Real.sqrt (p i) * Real.sqrt (q i) ≤ 1)
    (hc : ∀ i, ∑ j, Real.sqrt (a i j) * Real.sqrt (b i j) ≤ K)
    (hK : 0 ≤ K) :
    (∑ i, ∑ j, Real.sqrt (p i * a i j) * Real.sqrt (q i * b i j)) ≤ K := by
  have hfold (i : I) :
      (∑ j, Real.sqrt (p i * a i j) * Real.sqrt (q i * b i j))
       = Real.sqrt (p i) * Real.sqrt (q i) * (∑ j, Real.sqrt (a i j)*Real.sqrt (b i j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.sqrt_mul (hp i), Real.sqrt_mul (hq i)]
    ring
  simp_rw [hfold]
  calc
    _ ≤ ∑ i, Real.sqrt (p i)*Real.sqrt (q i)*K := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hc i) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = (∑ i, Real.sqrt (p i)*Real.sqrt (q i))*K := (Finset.sum_mul ..).symm
    _ ≤ 1*K := mul_le_mul_of_nonneg_right hm hK
    _ = K := one_mul K

-- Uniform conditional affinities multiply even for chain-rule factorizations;
-- local probabilities may depend on the full previously exposed prefix.
theorem affinityTower (v k : ℕ → ℝ) (v0 : v 0 ≤ 1)
    (hk : ∀ j, 0 ≤ k j) (hstep : ∀ j, v (j+1) ≤ v j*k j) (n : ℕ) :
    v n ≤ ∏ i ∈ Finset.range n, k i := by
  induction n with
  | zero => simpa using v0
  | succ n ih =>
    rw [Finset.prod_range_succ]
    exact (hstep n).trans (mul_le_mul_of_nonneg_right ih (hk n))

#print axioms affinityTower
#print axioms chord
#print axioms jensenGap
#print axioms antipodal_test
#print axioms complementAffinity
end D06SurfaceMismatch155
