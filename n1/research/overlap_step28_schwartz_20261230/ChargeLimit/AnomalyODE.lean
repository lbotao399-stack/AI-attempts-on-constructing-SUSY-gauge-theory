import ChargeLimit.AnomalyRescale

/-! Exact solution of the scalar scale equation. Neither coefficient
is required to be nonzero, positive or independent of the tests. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Complex

lemma evolve {G : ℝ → ℂ} (n : ℕ)
    (hd : ∀ t : ℝ, HasDerivAt G (-(n:ℂ) * G t) t)
    {s : ℝ} (hs : 0 < s) : G (-Real.log s) = (s:ℂ)^n * G 0 := by
  let F (t : ℝ) := exp ((n:ℂ) * t) * G t
  have he (t : ℝ) : HasDerivAt F 0 t := by
    have h : HasDerivAt (fun u : ℝ => exp ((n:ℂ)*u)) (exp ((n:ℂ)*t) * n) t := by
      simpa using (((hasDerivAt_id' t).ofReal_comp).const_mul (n:ℂ)).cexp
    have hh := h.mul (hd t)
    rw [show exp ((n:ℂ)*t) * n * G t + exp ((n:ℂ)*t) * (-(n:ℂ)*G t) = 0 by ring] at hh
    exact hh
  have hc := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) (-Real.log s) 0
  unfold F at hc
  rw [ofReal_neg,mul_neg,exp_neg,exp_nat_mul,← ofReal_exp,Real.exp_log hs,
    ofReal_zero,mul_zero,exp_zero,one_mul] at hc
  rw [← hc,mul_inv_cancel_left₀ (pow_ne_zero n (ofReal_ne_zero.mpr hs.ne'))]

lemma solve {F J : ℝ → ℂ} (hd : ∀ t, HasDerivAt F (J t) t)
    (hj : ∀ t, HasDerivAt J (-14 * J t - 48 * F t) t)
    {s : ℝ} (hs : 0 < s) :
    F (-Real.log s) = (s:ℂ)^6 * ((J 0 + 8 * F 0)/2) +
      (s:ℂ)^8 * ((-J 0 - 6 * F 0)/2) := by
  have h₁ (t : ℝ) : HasDerivAt (fun u => J u + 8 * F u)
      (-((6:ℕ):ℂ) * (J t + 8 * F t)) t := by
    rw [show -((6:ℕ):ℂ) * (J t + 8 * F t) =
        (-14 * J t - 48 * F t) + 8 * J t by push_cast; ring]
    exact (hj t).add ((hd t).const_mul 8)
  have h₂ (t : ℝ) : HasDerivAt (fun u => -J u - 6 * F u)
      (-((8:ℕ):ℂ) * (-J t - 6 * F t)) t := by
    rw [show -((8:ℕ):ℂ) * (-J t - 6 * F t) =
        -(-14 * J t - 48 * F t) - 6 * J t by push_cast; ring]
    exact (hj t).neg.sub ((hd t).const_mul 6)
  have ha := evolve 6 h₁ hs
  have hb := evolve 8 h₂ hs
  linear_combination ha / 2 + hb / 2

end ChargeLimit.Anomaly
