import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite autocorrelation/inverse-mask arithmetic. Fourier representation,
conditional Ward and physical scalar hypotheses are established separately. -/
namespace D06.MaskInversion110
open scoped BigOperators

theorem zeroModeMass (p z s : ℝ) (hs : s=p-z) :
    z+s=p := by linarith

theorem nonconstantBudget (p : ℝ) (hp : 1/2 < p) :
    p-p^2 < p^2 := by
  have h : 0 < p := by linarith
  nlinarith [mul_pos h (show 0 < 2*p-1 by linarith)]

theorem inverseGap (p : ℝ) :
    p^2-(p-p^2)=p*(2*p-1) := by ring

theorem inverseBudget (p : ℝ) (hp : 9/10 ≤ p) :
    1 / (p*(2*p-1)) ≤ (2:ℝ) := by
  have h : 0 ≤ p-9/10 := by linarith
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < 2*p-1 := by linarith
  apply (div_le_iff₀ (mul_pos hp0 hp1)).2
  nlinarith [sq_nonneg (p-9/10)]

theorem inverseMajorant (p z r B : ℝ)
    (hz : z=p^2) (hr : r=p-p^2) (hp : 1/2<p)
    (hB : (z-r)*B≤1) : B ≤ 1/(p*(2*p-1)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < 2*p-1 := by linarith
  apply (le_div_iff₀ (mul_pos hp0 hp1)).2
  rw [hz,hr] at hB
  nlinarith

theorem pairWeight {ι : Type*} (s : Finset ι) (u v : ι → ℝ)

    (hupper : ∀ i∈s, u i≤1 ∧ v i≤1) :
    (∑ i ∈ s, u i)+(∑ i ∈ s, v i)-(s.card:ℝ) ≤ ∑ i∈s,u i*v i := by
  calc
    _ = ∑ i∈s,(u i+v i-1) := by simp [Finset.sum_sub_distrib,Finset.sum_add_distrib]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hupper i hi
      nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]

theorem restorePair (w C D L a : ℝ) (hw : w ≠ 0)
    (h : w*C=D+L) : a*C=a*D/w+a*L/w := by
  field_simp
  nlinarith [congrArg (fun x : ℝ => a*x) h]

theorem angularBudget (a b Q p K : ℝ)
    (ha : a>0) (hp : p≥9/10) (hK : 0≤K) (_hb : 0≤b) (hQ : 0≤Q) :
    (a^2*b^4*Q*K)/(p*(2*p-1)) ≤ 2*a^2*b^4*Q*K := by
  have h := inverseBudget p hp
  have hpos : 0≤a^2*b^4*Q*K := by positivity
  calc
    _ = (a^2*b^4*Q*K)*(1/(p*(2*p-1))) := by ring
    _ ≤ (a^2*b^4*Q*K)*2 := mul_le_mul_of_nonneg_left h hpos
    _ = _ := by ring

#print axioms zeroModeMass
#print axioms nonconstantBudget
#print axioms inverseGap
#print axioms inverseBudget
#print axioms inverseMajorant
#print axioms pairWeight
#print axioms restorePair
#print axioms angularBudget
end D06.MaskInversion110
