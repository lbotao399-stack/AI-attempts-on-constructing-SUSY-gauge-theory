import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Shift

open MeasureTheory Set
open scoped Interval
namespace ActualCompactPrimitiveIBP
noncomputable section

theorem actualCompactPrimitiveStep (q f : ℕ→ℝ→ℝ) (R x : ℝ)
    (cq : ∀ j, Continuous (q j)) (cf : ∀ j, Continuous (f j))
    (dq : ∀ j t, HasDerivAt (q j) (q (j+1) t) t)
    (df : ∀ j t, HasDerivAt (f j) (f (j+1) t) t)
    (j l : ℕ) :
    (∫ t in (0:ℝ)..R, q j t*f (l+1) (x-t)) =
      (∫ t in (0:ℝ)..R, q (j+1) t*f l (x-t)) +
      q j 0*f l x - q j R*f l (x-R) := by
  have hv (t : ℝ) : HasDerivAt (fun s=>f l (x-s)) (-f (l+1) (x-t)) t :=
    (df l (x-t)).comp_const_sub x t
  have hvi : Continuous (fun t=> -f (l+1) (x-t)) :=
    ((cf (l+1)).comp (continuous_const.sub continuous_id)).neg
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u:=q j) (v:=fun t=>f l (x-t))
    (u':=q (j+1)) (v':=fun t=> -f (l+1) (x-t))
    (fun t _=>dq j t) (fun t _=>hv t)
    ((cq (j+1)).intervalIntegrable 0 R) (hvi.intervalIntegrable 0 R)
  simp only [mul_neg,intervalIntegral.integral_neg,sub_zero] at hi
  linarith only [hi]

theorem actualCompactPrimitiveFinite (q f : ℕ→ℝ→ℝ) (R x : ℝ) (n : ℕ)
    (cq : ∀ j, Continuous (q j)) (cf : ∀ j, Continuous (f j))
    (dq : ∀ j t, HasDerivAt (q j) (q (j+1) t) t)
    (df : ∀ j t, HasDerivAt (f j) (f (j+1) t) t)
    (qR : ∀ j≤n,q j R=0)
    (q0 : ∀ j<n,q j 0=0) (qn : q n 0=1) :
    (∫ t in (0:ℝ)..R, q 0 t*f (n+1) (x-t)) =
      f 0 x + ∫ t in (0:ℝ)..R, q (n+1) t*f 0 (x-t) := by
  let J (j : ℕ) : ℝ :=
    ∫ t in (0:ℝ)..R, q j t*f (n+1-j) (x-t)
  have hstep (j : ℕ) (hj : j≤n) :
      J j=J (j+1)+q j 0*f (n-j) x := by
    have he₁ : n+1-j=(n-j)+1 := by omega
    have he₂ : n+1-(j+1)=n-j := by omega
    simp only [J,he₁,he₂]
    rw [actualCompactPrimitiveStep q f R x cq cf dq df j (n-j)]
    simp [qR j hj]
  have hz (j : ℕ) (hj : j≤n) : J 0=J j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [ih (by omega),hstep j (by omega),q0 j (by omega)]
      simp
  have hlast := hstep n (le_refl n)
  rw [qn,Nat.sub_self,one_mul] at hlast
  have h := (hz n (le_refl n)).trans hlast
  simpa [J,add_comm] using h

end
end ActualCompactPrimitiveIBP
#print axioms ActualCompactPrimitiveIBP.actualCompactPrimitiveStep
#print axioms ActualCompactPrimitiveIBP.actualCompactPrimitiveFinite
