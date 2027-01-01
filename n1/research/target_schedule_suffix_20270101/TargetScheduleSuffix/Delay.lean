import TargetScheduleSuffix.Prices
import PaperStep13PolynomialDelay

/-! A single starting threshold for arbitrary nonuniform increments. The correction uses log v, with no substitution in the definition of the physical step. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open Paper.Step13PolynomialDelay XuGap.ActualU03SuperlogDelay948

def payment (C x : ℝ) : ℝ := C * (Real.log x) ^ ((1:ℝ)/100) / scaleS x

theorem payment_le {C x : ℝ} (c : 0 ≤ C) (a : 60 ≤ scale x) :
    payment C x ≤ polyCorrection C x := by
  have b : 0 ≤ Real.log x := by unfold scale at a; linarith
  refine le_trans ?_ (literal_correction_le C x c (by change 1 ≤ scale x; linarith))
  apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ c
  exact Real.rpow_le_rpow b (by change Real.log x ≤ 1 + Real.log x; linarith) (by norm_num)

def ready (C γ x : ℝ) : Prop :=
  0 < x ∧ 60 ≤ scale x ∧ 68 ≤ Real.log (Real.log x) ∧
  400*C ≤ γ*Real.exp ((Real.log (Real.log x))^2/2)

theorem subsequent {C γ x y : ℝ} (r : ready C γ x) (h : x ≤ y) (p : 0 ≤ γ) :
    ready C γ y := by
  obtain ⟨a,b,c,d⟩ := r
  have ll := Real.log_le_log (show 0 < Real.log x by unfold scale at b;linarith)
    (Real.log_le_log a h)
  refine ⟨a.trans_le h,b.trans (scale_mono a h),c.trans ll,d.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ p
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) ll 2) (by norm_num)

theorem physical_prices {C γ : ℝ} {v d : ℕ → ℝ} {n : ℕ}
    (c : 0 ≤ C) (g : 0 < γ) (r : ready C γ (v 0)) (mono : Monotone v)
    (inc : ∀ i < n, γ ≤ v (i+1) - v i ∧ v (i+1) - v i ≤ v i)
    (nn : ∀ i, 0 ≤ d i) (step : ∀ i < n, d i ≤ payment C (v i)) :
    Price (k:=n) (rho:=fun i => radius (v i)) (d:=d) := by
  refine prices mono r.1 r.2.1 nn ?_
  intro i hi
  obtain ⟨x,a,b,z⟩ := subsequent r (mono (Nat.zero_le i)) g.le
  obtain ⟨u,w⟩ := inc i hi
  have e := explicit_poly_delay (v i) (v (i+1)-v i) C x (g.trans_le u) c w
    (by unfold scale at a; linarith) b (z.trans (mul_le_mul_of_nonneg_right u (Real.exp_pos _).le))
  rw [add_sub_cancel] at e
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((step i hi).trans (payment_le c a)) (by norm_num))
    (show 0 ≤ scale (v (i+1)) ^ 32 by positivity)) e

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.payment
#print axioms TargetScheduleSuffix.payment_le
#print axioms TargetScheduleSuffix.ready
#print axioms TargetScheduleSuffix.subsequent
#print axioms TargetScheduleSuffix.physical_prices
