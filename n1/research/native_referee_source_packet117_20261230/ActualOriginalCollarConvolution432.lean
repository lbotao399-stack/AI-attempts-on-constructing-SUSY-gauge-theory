import ActualOriginalCollarScalar432
import Paper.Haar
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
noncomputable section
open Matrix Paper Real MeasureTheory Polynomial ActualOriginalCollarScalar432
namespace ActualOriginalCollarConvolution432

def traceCoord (u:SU2):ℝ := (trace u.val).re
def B (u:SU2):ℝ := originalBump (traceCoord u)
def Bsoft (u:SU2):ℝ := soft (cap (traceCoord u))
def J (u:SU2):ℝ := (240:ℝ)^2*jet (cap (traceCoord u))
def K:ℝ := 384*(240:ℝ)^4

theorem B_nonneg (u:SU2):0≤B u := by unfold B;rw [original_bump_exact];exact expNegInvGlue.nonneg _
theorem Bsoft_nonneg (u:SU2):0≤Bsoft u :=expNegInvGlue.nonneg _
theorem J_nonneg (u:SU2):0≤J u := by unfold J jet bump; positivity [expNegInvGlue.nonneg (cap (traceCoord u))]
theorem B_le_soft (u:SU2):B u≤Bsoft u := by
 unfold B Bsoft soft
 rw [original_bump_exact]
 unfold bump
 change expNegInvGlue (cap (traceCoord u))≤expNegInvGlue (2*cap (traceCoord u))
 by_cases h:0≤cap (traceCoord u)
 · exact expNegInvGlue.monotone (by linarith)
 · rw [expNegInvGlue.zero_of_nonpos (le_of_not_ge h),expNegInvGlue.zero_of_nonpos (by linarith)]

theorem J_sq (u:SU2):J u^2≤K*B u*Bsoft u := original_bump_square_bound (traceCoord u)

theorem trace_cont:Continuous traceCoord := Complex.continuous_re.comp (Continuous.matrix_trace continuous_subtype_val)
theorem cap_cont:Continuous cap := by unfold cap; fun_prop
theorem B_cont:Continuous B := by
 unfold B
 simp_rw [original_bump_exact]
 exact (actual_bump_smooth (n:=0)).continuous.comp (cap_cont.comp trace_cont)
theorem Bsoft_cont:Continuous Bsoft := by
 unfold Bsoft soft
 exact (expNegInvGlue.contDiff (n:=0)).continuous.comp (continuous_const.mul (cap_cont.comp trace_cont))
theorem J_cont:Continuous J := by
 unfold J
 have h:Continuous jet := by
  have hh:=expNegInvGlue.continuous_polynomial_eval_inv_mul ((Polynomial.X:ℝ[X])^2)
  convert hh using 1
  funext x
  simp only [jet, bump, Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
 exact continuous_const.mul (h.comp (cap_cont.comp trace_cont))

/-- Exact original autocorrelation and its supported softened majorant,
on the canonical normalized compact Haar measure. -/
def collar (u:SU2):ℝ := ∫ v, B v*B (u⁻¹*v) ∂Paper.haar
def softCollar (u:SU2):ℝ := ∫ v, Bsoft v*Bsoft (u⁻¹*v) ∂Paper.haar
def traceJetCollar (u:SU2):ℝ := ∫ v,B v*J (u⁻¹*v) ∂Paper.haar

/-- Native actual scalar trace-jet convolution coefficient bound. A
fixed group direction contributes its own bounded trace derivative
factor; this is the exact nonnegative coefficient of that source. -/
theorem actual_collar_traceJet_square (u:SU2) : traceJetCollar u^2≤K*collar u*softCollar u := by
 let f:SU2→ℝ:=fun v=>Real.sqrt (B v*B (u⁻¹*v))
 let g:SU2→ℝ:=fun v=>Real.sqrt (K*(Bsoft v*Bsoft (u⁻¹*v)))
 have hk:0≤K:=by unfold K; positivity
 have hfc:Continuous f:=Real.continuous_sqrt.comp (B_cont.mul (B_cont.comp (continuous_const.mul continuous_id)))
 have hgc:Continuous g:=Real.continuous_sqrt.comp (continuous_const.mul (Bsoft_cont.mul (Bsoft_cont.comp (continuous_const.mul continuous_id))))
 have hfi:MemLp f 2 Paper.haar:=hfc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
 have hgi:MemLp g 2 Paper.haar:=hgc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
 have hfn (v:SU2):0≤f v:=Real.sqrt_nonneg _
 have hgn (v:SU2):0≤g v:=Real.sqrt_nonneg _
 have hpoint (v:SU2):B v*J (u⁻¹*v)≤f v*g v := by
  apply (sq_le_sq₀ (mul_nonneg (B_nonneg _) (J_nonneg _)) (mul_nonneg (hfn v) (hgn v))).1
  rw [mul_pow,mul_pow,show f v^2=B v*B (u⁻¹*v) from Real.sq_sqrt (mul_nonneg (B_nonneg _) (B_nonneg _)),
    show g v^2=K*(Bsoft v*Bsoft (u⁻¹*v)) from Real.sq_sqrt (mul_nonneg hk (mul_nonneg (Bsoft_nonneg _) (Bsoft_nonneg _)))]
  calc
   B v^2*J (u⁻¹*v)^2≤B v^2*(K*B (u⁻¹*v)*Bsoft (u⁻¹*v)):=mul_le_mul_of_nonneg_left (J_sq _) (sq_nonneg _)
   _≤(B v*B (u⁻¹*v))*(K*(Bsoft v*Bsoft (u⁻¹*v))):=by
     calc
      B v^2*(K*B (u⁻¹*v)*Bsoft (u⁻¹*v)) = (B v*(K*B (u⁻¹*v)*Bsoft (u⁻¹*v)))*B v:=by ring
      _≤(B v*(K*B (u⁻¹*v)*Bsoft (u⁻¹*v)))*Bsoft v:=
        mul_le_mul_of_nonneg_left (B_le_soft v) (mul_nonneg (B_nonneg _) (mul_nonneg (mul_nonneg hk (B_nonneg _)) (Bsoft_nonneg _)))
      _=(B v*B (u⁻¹*v))*(K*(Bsoft v*Bsoft (u⁻¹*v))):=by ring
 have hjc:Continuous (fun v:SU2=>B v*J (u⁻¹*v)):=B_cont.mul (J_cont.comp (continuous_const.mul continuous_id))
 have hjint:Integrable (fun v:SU2=>B v*J (u⁻¹*v)) Paper.haar:=hjc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have hfgint:Integrable (fun v=>f v*g v) Paper.haar:=(hfc.mul hgc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 have h1:traceJetCollar u≤∫ v,f v*g v ∂Paper.haar:=integral_mono hjint hfgint hpoint
 have hH:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
   (ae_of_all _ hfn) (ae_of_all _ hgn) (by simpa using hfi) (by simpa using hgi)
 simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at hH
 have hf2:(fun v=>f v^2)=(fun v=>B v*B (u⁻¹*v)):=funext fun v=>Real.sq_sqrt (mul_nonneg (B_nonneg _) (B_nonneg _))
 have hg2:(fun v=>g v^2)=(fun v=>K*(Bsoft v*Bsoft (u⁻¹*v))):=funext fun v=>Real.sq_sqrt (mul_nonneg hk (mul_nonneg (Bsoft_nonneg _) (Bsoft_nonneg _)))
 rw [hf2,hg2,integral_const_mul] at hH
 change traceJetCollar u≤_ at h1
 have h2:traceJetCollar u≤Real.sqrt (collar u)*Real.sqrt (K*softCollar u):=h1.trans hH
 have hj0:0≤traceJetCollar u:=integral_nonneg fun _=>mul_nonneg (B_nonneg _) (J_nonneg _)
 have hc0:0≤collar u:=integral_nonneg fun _=>mul_nonneg (B_nonneg _) (B_nonneg _)
 have hs0:0 ≤ softCollar u:=integral_nonneg fun _=>mul_nonneg (Bsoft_nonneg _) (Bsoft_nonneg _)
 have hsq:traceJetCollar u^2≤(Real.sqrt (collar u)*Real.sqrt (K*softCollar u))^2:=
   (sq_le_sq₀ hj0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 h2
 rw [mul_pow,Real.sq_sqrt hc0,Real.sq_sqrt (mul_nonneg hk hs0)] at hsq
 nlinarith only [hsq]

#print axioms J_sq
#print axioms B_le_soft
#print axioms actual_collar_traceJet_square
end ActualOriginalCollarConvolution432
