import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace Paper
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Three pairings of a four-slot centered Gaussian moment. -/
def wick4 (C : ι → ι → ℝ) (i a b c : ι) : ℝ :=
  C i a*C b c + C i b*C a c + C i c*C a b

/-- Literal cubic mixed checked Wick contraction.  The 1/6 is the third
Taylor coefficient factorial; symmetry makes the 3 pairings equal. -/
theorem stationary_cubic_wick_contract (C : ι → ι → ℝ) (T : ι → ι → ι → ℝ)
    (hswap : ∀ a b c, T a b c=T b a c)
    (hcycle : ∀ a b c, T a b c=T b c a) (i : ι) :
    (1/6:ℝ)*(∑ a, ∑ b, ∑ c, T a b c * wick4 C i a b c)
      = (1/2:ℝ)*(∑ a, ∑ b, ∑ c, T a b c*C i a*C b c) := by
  let V := ∑ a, ∑ b, ∑ c, T a b c*C i a*C b c
  have h1 : (∑ a, ∑ b, ∑ c, T a b c*C i b*C a c)=V := by
    dsimp [V]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    apply Finset.sum_congr rfl; intro c hc
    rw [hswap b a c]
  have h2 : (∑ a, ∑ b, ∑ c, T a b c*C i c*C a b)=V := by
    calc
      _ = ∑ a, ∑ c, ∑ b, T a b c*C i c*C a b := by
        apply Finset.sum_congr rfl; intro a ha
        exact Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, T a b c*C i c*C a b := by
        exact Finset.sum_comm
      _ = V := by
        dsimp [V]
        apply Finset.sum_congr rfl; intro a ha
        apply Finset.sum_congr rfl; intro b hb
        apply Finset.sum_congr rfl; intro c hc
        rw [← hcycle a b c]
  simp only [wick4,mul_add,Finset.sum_add_distrib]
  simp_rw [← mul_assoc]
  change (1/6:ℝ)*V + (1/6:ℝ)*(∑ a, ∑ b, ∑ c, T a b c*C i b*C a c)
    + (1/6:ℝ)*(∑ a, ∑ b, ∑ c, T a b c*C i c*C a b) = (1/2:ℝ)*V
  rw [h1,h2]
  ring

/-- Finite mean correction identity.  C is the actual β-scaled covariance
once β C = Hinv has been verified.  The connected cubic correction
−β E[x_i R3] equals the Gaussian expectation of the stationary second
root −(1/2) Hinv·T[x,x].  No higher remainder or covariance estimate. -/
theorem stationary_mean_shift (β : ℝ) (C Hinv : ι → ι → ℝ)
    (T : ι → ι → ι → ℝ)
    (hscale : ∀ i a, β*C i a=Hinv i a)
    (hswap : ∀ a b c, T a b c=T b a c)
    (hcycle : ∀ a b c, T a b c=T b c a) (i : ι) :
    -β*((1/6:ℝ)*(∑ a, ∑ b, ∑ c, T a b c * wick4 C i a b c))
      = -(1/2:ℝ)*(∑ a, ∑ b, ∑ c, T a b c*Hinv i a*C b c) := by
  rw [stationary_cubic_wick_contract C T hswap hcycle i]
  have h : β*(∑ a, ∑ b, ∑ c, T a b c*C i a*C b c)
      = ∑ a, ∑ b, ∑ c, T a b c*Hinv i a*C b c := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    apply Finset.sum_congr rfl; intro c hc
    rw [← hscale i a]; ring
  calc
    _ = -(1/2:ℝ)*(β*(∑ a, ∑ b, ∑ c, T a b c*C i a*C b c)) := by ring
    _ = _ := by rw [h]

#print axioms stationary_cubic_wick_contract
#print axioms stationary_mean_shift
end
end Paper
