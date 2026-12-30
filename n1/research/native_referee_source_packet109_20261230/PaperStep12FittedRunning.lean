import PaperStep12FixedHistoryEndpoint
import PaperStep13ScalarAssembly

/-! Actual scalar return (not a new recurrence): the same fitted trial
whose outputs equal consecutive physical inputs has a uniformly
bounded moving stationary endpoint error and a logarithmically
bounded allowed O(g²) ordinary correction. -/
noncomputable section
open scoped BigOperators
open Finset Set
namespace Paper.Step12FittedRunning
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step12FixedHistoryEndpoint

theorem fitted_total_identity {k:ℕ} (P:ActualFit k) (δ:ℂ) (b:Trial k)
    (hfit:phi P.c δ P.delta b=b) :
    (b 0).re-(b (Fin.last k)).re =
      ∑ j∈range k,((P.m j).re-(P.delta b j).re) := by
  have h0:=congrFun hfit 0
  have hk:=congrFun hfit (Fin.last k)
  simp only [phi,ActualFit.c,centers,Fin.val_zero,Fin.val_last,sum_range_zero,sub_zero,
    add_zero] at h0 hk
  rw [←h0,←hk]
  simp only [Complex.sub_re,Complex.add_re,Complex.re_sum,sum_sub_distrib]
  ring

/-- Stationary endpoint and ordinary grade correction on the ACTUAL
fitted trajectory, in physical inverse coupling β/4. -/
theorem actual_fitted_running_bound {k:ℕ} (P:ActualFit k) (δ:ℂ) (b:Trial k)
    (hfit:phi P.c δ P.delta b=b)
    (L x C K A:ℝ) (hx:0<x) (hC:0≤C)
    (r:ℕ→ℝ)
    (hm:(∑ j∈range k,|(P.m j).re-slope L|)≤K)
    (hd:∀ j<k,|(P.delta b j).re|≤C/(x+j+1)+r j)
    (hr:(∑ j∈range k,r j)≤A) :
    |((b 0).re-(b (Fin.last k)).re)/4-k*slope L/4|≤
      (K+C*(Real.log (x+k)-Real.log x)+A)/4 := by
  rw [fitted_total_identity P δ b hfit]
  have he:(∑ j∈range k,((P.m j).re-(P.delta b j).re))/4-k*slope L/4=
      (∑ j∈range k,(((P.m j).re-slope L)-(P.delta b j).re))/4 := by
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hδsum:(∑ j∈range k,|(P.delta b j).re|)≤
      C*(Real.log (x+k)-Real.log x)+A := by
    calc
      _≤∑ j∈range k,(C/(x+j+1)+r j):=
        sum_le_sum (fun j hj=>hd j (mem_range.mp hj))
      _=C*(∑ j∈range k,1/(x+j+1))+(∑ j∈range k,r j):=by
        rw [sum_add_distrib,mul_sum]
        congr 1
        apply sum_congr rfl
        intro j _
        rw [mul_one_div]
      _≤_:=add_le_add (mul_le_mul_of_nonneg_left (harmonic_grade_four x hx k) hC) hr
  calc
    _≤∑ j∈range k,|((P.m j).re-slope L)-(P.delta b j).re|:=abs_sum_le_sum_abs _ _
    _≤∑ j∈range k,(|(P.m j).re-slope L|+|(P.delta b j).re|):=
      sum_le_sum (fun j _=>abs_sub _ _)
    _≤K+C*(Real.log (x+k)-Real.log x)+A:=by
      rw [sum_add_distrib]
      linarith

end Paper.Step12FittedRunning
#print axioms Paper.Step12FittedRunning.fitted_total_identity
#print axioms Paper.Step12FittedRunning.actual_fitted_running_bound
