import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Step08MarkedStationaryWickKernel
namespace Paper
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

/-- Three pairings of a four-slot centered Gaussian moment. -/
def markedWick3 (C E : ι → ι → ℝ) (i a b c : ι) : ℝ :=
  C i a*E b c + C i b*E a c + C i c*E a b

/-- Literal cubic mixed checked Wick contraction.  The 1/6 is the third
Taylor coefficient factorial; symmetry makes the 3 pairings equal. -/
theorem stationary_noncentral_cubic_wick_contract (C E : ι → ι → ℝ) (T : ι → ι → ι → ℝ)
    (hswap : ∀ a b c, T a b c=T b a c)
    (hcycle : ∀ a b c, T a b c=T b c a) (i : ι) :
    (1/6:ℝ)*(∑ a, ∑ b, ∑ c, T a b c * markedWick3 C E i a b c)
      = (1/2:ℝ)*(∑ a, ∑ b, ∑ c, T a b c*C i a*E b c) := by
  let V := ∑ a, ∑ b, ∑ c, T a b c*C i a*E b c
  have h1 : (∑ a, ∑ b, ∑ c, T a b c*C i b*E a c)=V := by
    dsimp [V]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a ha
    apply Finset.sum_congr rfl; intro b hb
    apply Finset.sum_congr rfl; intro c hc
    rw [hswap b a c]
  have h2 : (∑ a, ∑ b, ∑ c, T a b c*C i c*E a b)=V := by
    calc
      _ = ∑ a, ∑ c, ∑ b, T a b c*C i c*E a b := by
        apply Finset.sum_congr rfl; intro a ha
        exact Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, T a b c*C i c*E a b := by
        exact Finset.sum_comm
      _ = V := by
        dsimp [V]
        apply Finset.sum_congr rfl; intro a ha
        apply Finset.sum_congr rfl; intro b hb
        apply Finset.sum_congr rfl; intro c hc
        rw [← hcycle a b c]
  simp only [markedWick3,mul_add,Finset.sum_add_distrib]
  simp_rw [← mul_assoc]
  change (1/6:ℝ)*V + (1/6:ℝ)*(∑ a, ∑ b, ∑ c, T a b c*C i b*E a c)
    + (1/6:ℝ)*(∑ a, ∑ b, ∑ c, T a b c*C i c*E a b) = (1/2:ℝ)*V
  rw [h1,h2]
  ring


/-- If E_{bc}=u_bu_c+C_{bc}, the exact centered contraction separates
the external quadratic evaluation from the internal covariance trace. -/
theorem stationary_noncentral_split (C : ι → ι → ℝ) (T : ι → ι → ι → ℝ)
    (u : ι → ℝ)
    (hswap : ∀ a b c, T a b c=T b a c)
    (hcycle : ∀ a b c, T a b c=T b c a) (i : ι) :
    (1/6:ℝ)*(∑ a, ∑ b, ∑ c, T a b c *
       markedWick3 C (fun b c => u b*u c+C b c) i a b c)
      = (1/2:ℝ)*(∑ a, ∑ b, ∑ c, T a b c*C i a*(u b*u c))
        + (1/2:ℝ)*(∑ a, ∑ b, ∑ c, T a b c*C i a*C b c) := by
  rw [stationary_noncentral_cubic_wick_contract C _ T hswap hcycle i]
  simp only [mul_add,Finset.sum_add_distrib]

/-- Linear color covector invariant under both proper π rotations around
two distinct coordinate axes has no adjoint component (Fin 3). -/
theorem paired_color_tadpole_zero (v : Fin 3 → ℝ)
    (h0 : ∀ c, v c=(if c=0 then 1 else -1)*v c)
    (h1 : ∀ c, v c=(if c=1 then 1 else -1)*v c) : v=0 := by
  funext c
  fin_cases c
  · have h := h1 0
    norm_num at h
    change v 0=0
    linarith
  · have h := h0 1
    norm_num at h
    change v 1=0
    linarith
  · have h := h0 2
    rw [if_neg (by decide : (2 : Fin 3) ≠ 0)] at h
    norm_num at h
    change v 2=0
    linarith

/-- The finite mark applied to the actual stationary second-root equation
ν₂−H⁻¹ dR₃=a₂.  There is no new coefficient or mean convention. -/
theorem marked_stationary_second_root (w ν a grad : ι → ℝ)
    (Hinv : ι → ι → ℝ)
    (ha : ∀ i, ν i - (∑ j, Hinv i j*grad j)=a i) :
    (∑ i, w i*ν i) - (∑ i, w i*(∑ j, Hinv i j*grad j))
      = ∑ i, w i*a i := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_sub,ha]

#print axioms stationary_noncentral_cubic_wick_contract
#print axioms stationary_noncentral_split
#print axioms paired_color_tadpole_zero
#print axioms marked_stationary_second_root
end
end Paper
