import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Recover the first q degrees from finitely many scalar evaluations

Only coefficients of the clipped comparison are interpolated. No
individual eigenvalue, eigenvector, or chosen subset is interpolated.
-/

noncomputable section
open scoped Matrix BigOperators
namespace XuGap.WardDefect

variable {N : ℕ} (p q : ℕ)

def node (i : Fin (N+1)) : ℝ := (i.val : ℝ) ^ (2*p)

theorem node_injective (hp : 0 < p) : Function.Injective (node (N := N) p) := by
  have h : StrictMono (node (N := N) p) := by
    intro i j hij
    apply pow_lt_pow_left₀ (a := (i.val:ℝ)) (b := (j.val:ℝ)) _ (by positivity) (by omega)
    exact_mod_cast (show i.val < j.val from hij)
  exact h.injective

def weight (i : Fin (N+1)) : ℝ :=
  ∑ j : Fin (N+1), (if j.val ≤ q then (1:ℝ) else 0) * (Matrix.vandermonde (node p))⁻¹ j i

theorem weight_degree (hp : 0 < p) {d : ℕ} (hd : d ≤ N) :
    (∑ i : Fin (N+1), weight p q i * (node p i)^d) = if d ≤ q then 1 else 0 := by
  let k : Fin (N+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  let A := Matrix.vandermonde (node (N := N) p)
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr (node_injective p hp))
  have he (j : Fin (N+1)) :
      (∑ i : Fin (N+1), A⁻¹ j i * (node p i)^d) = if j = k then 1 else 0 := by
    change (A⁻¹ * A) j k = _
    rw [Matrix.nonsing_inv_mul _ hu,Matrix.one_apply]
  simp only [weight,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,show Matrix.vandermonde (node (N := N) p) = A from rfl,he]
  simp [k]

#print axioms XuGap.WardDefect.node
#print axioms XuGap.WardDefect.node_injective
#print axioms XuGap.WardDefect.weight
#print axioms XuGap.WardDefect.weight_degree

end XuGap.WardDefect
