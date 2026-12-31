import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic
noncomputable section
open Real Polynomial
namespace ActualOriginalCollarScalar432

def bump (s:ℝ):ℝ := expNegInvGlue s
def soft (s:ℝ):ℝ := expNegInvGlue (2*s)
def jet (s:ℝ):ℝ := (s⁻¹)^2*bump s

theorem actual_bump_jet (s:ℝ) : HasDerivAt bump (jet s) s := by
  have h:=expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1:ℝ[X]) s
  change HasDerivAt (fun x=>expNegInvGlue x) (jet s) s
  simpa [bump,jet] using h

theorem actual_bump_smooth {n:ℕ∞} : ContDiff ℝ n bump := expNegInvGlue.contDiff

theorem actual_soft_same_zero (s:ℝ) : soft s=0 ↔ bump s=0 := by
 rw [soft,bump,expNegInvGlue.zero_iff_nonpos,expNegInvGlue.zero_iff_nonpos]
 constructor <;> intro h <;> linarith

theorem actual_jet_zero (s:ℝ) (h:bump s=0) : jet s=0 := by simp [jet,h]

/-- Explicit no-inverse derivative-square bound for the exact original
bump, softened by one half of the exponent. -/
theorem actual_bump_square_bound (s:ℝ) : (jet s)^2 ≤ 384*bump s*soft s := by
 by_cases hs:0<s
 · have hs2:0<2*s:=by positivity
   have hx:0≤s⁻¹/2:=by positivity
   have hp:=Real.pow_div_factorial_le_exp (s⁻¹/2) hx 4
   norm_num at hp
   have hh:(s⁻¹)^4≤384*Real.exp (s⁻¹/2):=by
     nlinarith only [hp]
   have hsoft:(2*s)⁻¹=s⁻¹/2:=by field_simp
   simp only [jet,bump,soft,expNegInvGlue,if_neg hs.not_ge,if_neg hs2.not_ge,hsoft]
   calc
    ((s⁻¹)^2*Real.exp (-s⁻¹))^2=(s⁻¹)^4*(Real.exp (-s⁻¹))^2:=by ring
    _≤(384*Real.exp (s⁻¹/2))*(Real.exp (-s⁻¹))^2:=
      mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _=384*Real.exp (-s⁻¹)*Real.exp (-(s⁻¹/2)):=by
      rw [pow_two]
      calc
       (384*Real.exp (s⁻¹/2))*(Real.exp (-s⁻¹)*Real.exp (-s⁻¹)) =
        384*((Real.exp (s⁻¹/2)*Real.exp (-s⁻¹))*Real.exp (-s⁻¹)):=by ring
       _=384*Real.exp (-s⁻¹)*Real.exp (-(s⁻¹/2)):=by
        rw [←Real.exp_add,show s⁻¹/2+-s⁻¹= -(s⁻¹/2) by ring]
        ring
 · have hzero:bump s=0:=expNegInvGlue.zero_of_nonpos (le_of_not_gt hs)
   simp [jet,hzero]

def cap (t:ℝ):ℝ := 1-(240:ℝ)^2*(2-t)
/-- Literal original ActualFiniteSU2OverlapU01 cutoffBump as function
of the true fundamental trace scalar. -/
def originalBump (t:ℝ):ℝ :=
 if (240:ℝ)^2*(2-t)<1 then Real.exp (-(1-(240:ℝ)^2*(2-t))⁻¹) else 0

theorem original_bump_exact (t:ℝ) : originalBump t=bump (cap t) := by
 unfold originalBump bump cap expNegInvGlue
 split_ifs with h1 h2 h2
 · exfalso; linarith
 · rfl
 · rfl
 · exfalso; linarith

theorem original_bump_jet (t:ℝ) : HasDerivAt originalBump ((240:ℝ)^2*jet (cap t)) t := by
 have hcap:HasDerivAt cap ((240:ℝ)^2) t:=by
  unfold cap
  simpa using (hasDerivAt_const t (1:ℝ)).fun_sub (((hasDerivAt_const t (2:ℝ)).fun_sub (hasDerivAt_id t)).const_mul ((240:ℝ)^2))
 have h:HasDerivAt (fun t=>bump (cap t)) (jet (cap t)*(240:ℝ)^2) t:=(actual_bump_jet (cap t)).comp t hcap
 simpa only [←original_bump_exact,mul_comm] using h

theorem original_bump_square_bound (t:ℝ) : ((240:ℝ)^2*jet (cap t))^2 ≤
  (384*(240:ℝ)^4)*originalBump t*soft (cap t) := by
 rw [original_bump_exact]
 calc
  ((240:ℝ)^2*jet (cap t))^2=(240:ℝ)^4*(jet (cap t))^2:=by ring
  _≤(240:ℝ)^4*(384*bump (cap t)*soft (cap t)):=
   mul_le_mul_of_nonneg_left (actual_bump_square_bound (cap t)) (by positivity)
  _=_:=by ring

#print axioms actual_bump_jet
#print axioms actual_bump_smooth
#print axioms actual_soft_same_zero
#print axioms actual_bump_square_bound
#print axioms original_bump_exact
#print axioms original_bump_jet
#print axioms original_bump_square_bound
end ActualOriginalCollarScalar432
