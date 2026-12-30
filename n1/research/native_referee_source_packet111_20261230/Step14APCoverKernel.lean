import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
namespace Paper.APCoverKernel
open scoped BigOperators
noncomputable section

/-- Physical four-axis spin-period character, specialized to every fixed
parity. No choice of a new gauge or spin law. -/
def phase {r : ℕ} (odd : Bool) (n : Fin r → ℤ) : ℂ :=
  if odd then (-1:ℂ)^(∑ i,n i) else 1

theorem phase_norm {r : ℕ} (odd : Bool) (n : Fin r→ℤ) : ‖phase odd n‖=1 := by
  cases odd <;> simp [phase,norm_zpow]

theorem phase_zero {r : ℕ} (odd : Bool) : phase odd (0:Fin r→ℤ)=1 := by
  cases odd <;> simp [phase]

theorem phase_add {r : ℕ} (odd : Bool) (n m : Fin r→ℤ) :
    phase odd (n+m)=phase odd n*phase odd m := by
  cases odd
  · simp [phase]
  · simp only [phase, if_true, Pi.add_apply, Finset.sum_add_distrib,
      zpow_add₀ (by norm_num : (-1:ℂ)≠0)]

/-- Reindex an actual cover sum. `read (n+m)` is the same profile translated
by one full period m. This equality between total sums also holds for
summable families (the physical compact supports are finite). -/
theorem cover_translate {r : ℕ} (odd : Bool) (m : Fin r→ℤ)
    (read : (Fin r→ℤ)→ℂ) :
    (∑' n,phase odd n*read (n+m))=phase odd (-m)*(∑' n,phase odd n*read n) := by
  calc
    _ = ∑' n,phase odd (-m)*(phase odd (n+m)*read (n+m)) := by
      apply tsum_congr
      intro n
      have hp := phase_add odd (-m) (n+m)
      have h : -m+(n+m)=n := by
        rw [add_comm n m,←add_assoc,neg_add_cancel,zero_add]
      rw [h] at hp
      rw [hp,mul_assoc]
    _ = phase odd (-m)*(∑' n,phase odd (n+m)*read (n+m)) := tsum_mul_left
    _ = _ := by
      congr 1
      exact (Equiv.addRight m).tsum_eq (fun n=>phase odd n*read n)

theorem cover_single {r : ℕ} (odd : Bool) (read : (Fin r→ℤ)→ℂ)
    (h : ∀n,n≠0 → read n=0) :
    (∑' n,phase odd n*read n)=read 0 := by
  rw [tsum_eq_single 0]
  · rw [phase_zero,one_mul]
  · intro n hn
    rw [h n hn,mul_zero]

/-- The actual finite lattice sum has a coefficient for every ordered site
tuple; a separate full-period shift in each slot multiplies the whole
sum by the product character, of unit absolute value. -/
theorem finite_source_phase {r k : ℕ} {X : Type*} [Fintype X]
    (C : X→ℂ) (odd : Fin k→Bool) (n : Fin k→Fin r→ℤ)
    (read : Fin k→X→ℂ) :
    ‖∑ x,C x * ∏j,phase (odd j) (n j)*read j x‖=
      ‖∑ x,C x * ∏j,read j x‖ := by
  have h : (∑ x,C x * ∏j,phase (odd j) (n j)*read j x)=
      (∏j,phase (odd j) (n j))*(∑ x,C x * ∏j,read j x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.prod_mul_distrib]
    ac_rfl
  rw [h,norm_mul,norm_prod]
  simp [phase_norm]

#print axioms phase_norm
#print axioms phase_zero
#print axioms phase_add
#print axioms cover_translate
#print axioms cover_single
#print axioms finite_source_phase
end
end Paper.APCoverKernel
