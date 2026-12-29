import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace XuGap.NativeSchwartz
noncomputable section

/-- Exact first scale overshoot from actual subpower next ratio. -/
theorem originalU06SeparationScale851 {M L C A ε:ℝ}
    (hM:0<M) (hε:0<ε) (hC:0≤C) (hA:0<A)
    (hprev:M≤A*ε^(-2:ℝ)) (hL:L≤C*M^(1/2:ℝ)) :
    M*L≤ C*A^(3/2:ℝ)*ε^(-3:ℝ) := by
  calc
    M*L≤M*(C*M^(1/2:ℝ)):=mul_le_mul_of_nonneg_left hL hM.le
    _=C*M^(3/2:ℝ):=by
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hM,Real.rpow_one]
      ring
    _≤C*(A*ε^(-2:ℝ))^(3/2:ℝ):=mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hM.le hprev (by norm_num)) hC
    _= _ := by
      rw [Real.mul_rpow hA.le (by positivity),←Real.rpow_mul hε.le]
      rw [show (-2:ℝ)*(3/2)=-3 by norm_num]
      ring

/-- Original cover cost with the actual scale M and ball subpower bound;
cancel M^{-1} from a_l=a0/M, not the label separation. -/
theorem originalU06SeparatedCover851 {M ε b a0 c C n q A:ℝ}
    (hM:0<M) (_hε:0<ε) (ha:0<a0) (_hC:0<C) (_hA:0≤A)
    (hc:0≤c) (hn:0≤n) (hq:0≤q)
    (hsep:A*M^(-1/2:ℝ)≤ε) (hb:b≤C*M^(1/20:ℝ))
    (hcover:c*q*ε≤n*b*(a0/M)) :
    c*q*A*M^(9/20:ℝ)≤n*C*a0 := by
  have hl : c*q*(A*M^(-1/2:ℝ)) ≤ n*(C*M^(1/20:ℝ))*(a0/M) :=
    (mul_le_mul_of_nonneg_left hsep (by positivity)).trans
      (hcover.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb hn) (by positivity)))
  have hf:=mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hM.le (19/20))
  have lhs : c*q*(A*M^(-1/2:ℝ))*M^(19/20:ℝ)=c*q*A*M^(9/20:ℝ) := by
    calc
      _ = c*q*A*(M^(-1/2:ℝ)*M^(19/20:ℝ)):=by ring
      _ = _ := by rw [←Real.rpow_add hM]; congr 2; ring
  have rhs : n*(C*M^(1/20:ℝ))*(a0/M)*M^(19/20:ℝ)=n*C*a0 := by
    calc
      _ = n*C*a0*(M^(1/20:ℝ)*M^(19/20:ℝ))/M := by ring
      _ = _ := by
        rw [←Real.rpow_add hM,show (1/20:ℝ)+19/20=1 by norm_num,Real.rpow_one,mul_div_cancel_right₀ _ hM.ne']
  rwa [lhs,rhs] at hf

#print axioms originalU06SeparationScale851
#print axioms originalU06SeparatedCover851
end
end XuGap.NativeSchwartz
