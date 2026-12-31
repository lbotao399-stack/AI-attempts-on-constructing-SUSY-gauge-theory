import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace EffectiveAllpathRatioReceipt

/-- Pointwise charge by changed read roots. It suffices to charge one
root but counting every changed root overestimates positively. -/
theorem changed_root_bound {I X : Type*} [Fintype I] [DecidableEq X]
    (D : Finset X) (a : I → ℝ) (reads : I → Finset X)
    (H : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hh : ∀ x ∈ D, ∑ i : I, (if x ∈ reads i then a i else 0) ≤ H) :
    (∑ i : I, (if (D ∩ reads i).Nonempty then a i else 0)) ≤ (D.card:ℝ)*H := by
  classical
  calc
    _ ≤ ∑ i : I, ∑ x ∈ D, (if x ∈ reads i then a i else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with hn
      · obtain ⟨x,hx⟩ := hn
        have hD : x∈D := (Finset.mem_inter.mp hx).1
        have hr : x∈reads i := (Finset.mem_inter.mp hx).2
        calc
          a i = (if x ∈ reads i then a i else 0) := by simp [hr]
          _ ≤ _ := Finset.single_le_sum (f:=fun y => if y ∈ reads i then a i else 0)
            (fun y _ => by split_ifs <;> simp [ha]) hD
      · exact Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [ha])
    _ = ∑ x ∈ D, ∑ i : I, (if x ∈ reads i then a i else 0) := by
      rw [Finset.sum_comm]
    _ ≤ ∑ x ∈ D, H := Finset.sum_le_sum hh
    _ = (D.card:ℝ)*H := by simp

/-- Gaussian source price counts the two endpoint root cases and the
covariance root case once each; actual odd signs do not increase l1. -/
theorem gaussian_root_price (BS RS Rb Bb : ℝ) :
    (BS*Rb^2+Bb*RS*Rb+Bb*RS*Rb)/2 =
      BS*Rb^2/2+Bb*RS*Rb := by ring

/-- An original warning quarter reserve paid by the complete block
endpoint logarithm, with the literal four-link cell census. -/
theorem warning_price (H N xi P v : ℝ) (hN : 0 < N) (hv : 0 ≤ v)
    (hH : H ≤ xi*P/(64*N)) :
    2*H*(4*N*v) ≤ xi*P*v/8 := by
  have hh : H*(64*N) ≤ xi*P := (le_div_iff₀ (by positivity : 0<64*N)).1 hH
  have hh' := mul_le_mul_of_nonneg_right hh hv
  nlinarith

/-- The stronger half warning price permits the old shared-event attenuation. -/
theorem half_warning_price (H N xi P v : ℝ) (hN : 0 < N) (hv : 0 ≤ v)
    (hH : H ≤ xi*P/(128*N)) :
    2*H*(4*N*v) ≤ xi*P*v/16 := by
  have hh : H*(128*N) ≤ xi*P := (le_div_iff₀ (by positivity : 0<128*N)).1 hH
  have hh' := mul_le_mul_of_nonneg_right hh hv
  nlinarith

theorem attenuated_alarm (a xi P : ℝ) :
    (a*Real.exp (-(xi*P)/4))*Real.exp (xi*P/16) =
       a*Real.exp (-3*xi*P/16) := by
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Packet gain separate from warning price. -/
theorem packet_reserve (gain old body : ℝ)
    (h : old+body ≤ gain/2) :
    -gain+old+body ≤ -gain/2 := by linarith

/-- Literal differentiated Gaussian invoice includes both source-end
terms and the middle covariance derivative. -/
theorem endpoint_derivative_price (s b m v : ℝ) :
    s*b*v/2+s*b*v/2+s^2*b^2*m/2 =
      s*b*v+s^2*b^2*m/2 := by ring

#print axioms changed_root_bound
#print axioms gaussian_root_price
#print axioms warning_price
#print axioms half_warning_price
#print axioms attenuated_alarm
#print axioms packet_reserve
#print axioms endpoint_derivative_price
end EffectiveAllpathRatioReceipt
