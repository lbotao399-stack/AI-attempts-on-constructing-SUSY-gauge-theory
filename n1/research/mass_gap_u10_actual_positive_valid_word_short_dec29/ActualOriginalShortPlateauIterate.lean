import XuGap.ActualOriginalShortDegreeRescale
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace XuGap
open scoped BigOperators
/-- Actual fixed labelled plateau, after weighted partition bound.
The one-step coefficient depends on actual index j and q but not
the step. Retain the same homogeneous |J| degree through all 3K steps. -/
theorem actualShortPlateauIterate {J:Type} (d:J→Nat) (p e s:Nat→J→ℝ)
    (M B τ:ℝ) (hM:1≤M) (hB:1≤B) (hτ:0≤τ)
    (hd:∀ j,0<d j) (hs:∀ n j,0≤s n j)
    (h0:∀ j,p 0 j+e 0 j≤M^(d j)∧e 0 j≤τ*M^(d j))
    (hstep:∀ n j, (∀ j',p n j'+e n j'≤(M*B^n)^(d j')∧e n j'≤τ*(M*B^n)^(d j'))→
      p (n+1) j+e (n+1) j≤B*(M*B^n)^(d j)∧
        e (n+1) j+s (n+1) j≤τ*(B*(M*B^n)^(d j))):
    ∀ n j,p n j+e n j≤(M*B^n)^(d j)∧e n j≤τ*(M*B^n)^(d j):=by
  intro n
  induction n with
  | zero=>simpa using h0
  | succ n ih=>
    intro j
    obtain ⟨hp,he⟩:=hstep n j ih
    have hMn:1≤M*B^n:=by
      have hBn:1≤B^n:=one_le_pow₀ hB
      nlinarith
    have h:=actualShortDegreeRescale (M*B^n) B τ (p (n+1) j) (e (n+1) j) (s (n+1) j)
      (d j) hMn hB hτ (hd j) (hs (n+1) j) hp he
    rw [pow_succ,←mul_assoc,mul_comm (M*B^n) B]
    exact ⟨h.1,h.2.1⟩
#print axioms actualShortPlateauIterate
end XuGap
