import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

namespace D06DenseListReview129

/-- In any real coordinate model, a center-odd magnetic product has zero
compression to a fixed electric parity. Absorb the parity eigenvalue in Q. -/
theorem sameParityCompression {ι : Type*} (E Q S : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (leftQ : ∀ x, E (Q x) = E x) (rightQ : ∀ x, Q (E x) = E x)
    (anti : ∀ x, Q (S x) = - S (Q x)) (x : ι → ℝ) : E (S (E x)) = 0 := by
  have h : E (S (E x)) = - E (S (E x)) := by
    calc
      _ = E (Q (S (E x))) := (leftQ _).symm
      _ = - E (S (E x)) := by rw [anti, rightQ, map_neg]
  funext i
  have hi := congrFun h i
  change E (S (E x)) i = -(E (S (E x)) i) at hi
  change E (S (E x)) i = 0
  linarith

/-- A strictly-low Hamming roster and its full supported flip cannot both pass.
An even-cardinality tie belongs to the bad event on both sides. -/
theorem thresholdOrthogonal (n k : ℤ) (low : 2*k<n) : ¬ 2*(n-k)<n := by
  linarith

/-- Algebraic two-sided leakage identity underlying the trace-ideal bound:
if the good-to-good compression of a twist vanishes, each term includes one tail. -/
theorem twoSidedLeakage {α : Type*} [Ring α] (A Q T : α) (sep : T*Q*T=0) :
    A*Q*A = A*(1-T)*Q*A + A*T*Q*(1-T)*A := by
  calc
    _ = A*(1-T)*Q*A + A*T*Q*(1-T)*A + A*(T*Q*T)*A := by noncomm_ring
    _ = _ := by rw [sep]; simp

/-- A list has at most its cardinal times the one-roster overlap even with
arbitrary multiplicities inside the parity blocks. -/
theorem electricList {ι : Type*} (I : Finset ι) (energy : ι → ℝ) (u : ℝ)
    (one : ∀ i ∈ I, energy i ≤ u) : (∑ i ∈ I, energy i) ≤ I.card * u := by
  calc
    _ ≤ ∑ _i ∈ I, u := Finset.sum_le_sum one
    _ = _ := by simp

/-- Regroup any Fourier envelope through a syndrome map with equal-sized
fibers; the outside cardinal is the fiber size, not the number of syndromes. -/
theorem equalFiberBudget {ι κ : Type*} [DecidableEq κ] (s : Finset ι)
    (t : Finset κ) (g : ι → κ) (k : ℕ) (w : κ → ℝ)
    (maps : ∀ i ∈ s, g i ∈ t)
    (fibs : ∀ j ∈ t, (s.filter (fun i => g i = j)).card = k) :
    (∑ i ∈ s, w (g i)) = k * (∑ j ∈ t, w j) := by
  rw [← Finset.sum_fiberwise_of_maps_to' maps w, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [fibs j hj]

#print axioms equalFiberBudget
#print axioms sameParityCompression
#print axioms thresholdOrthogonal
#print axioms twoSidedLeakage
#print axioms electricList
end D06DenseListReview129
