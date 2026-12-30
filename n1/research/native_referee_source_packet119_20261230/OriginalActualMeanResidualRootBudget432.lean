import OriginalActualMeanResidualDerivative432
import OriginalActualPhysicalWindowExponentialBind432
import OriginalActualSelectedWindowMean851
import Mathlib.Tactic
/-! Original (10.20) rare mean residual first derivative. Actual
differentiated expression is the derivative of the rare identity, so
every term is priced with true E or E' margin, never with a cancellation
between separately absolute large terms. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMeanResidualRootBudget432
open ActualPhysicalWindowResidual851 ActualSelectedWindowMean851
 OriginalActualPhysicalWindowDefectJet432 OriginalActualMeanResidualDerivative432
 ActualPrincipalPathPower851 ActualRowColQuadratic851
variable {G:Type} [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
theorem actual_matvec_marked (M:Matrix G G ℝ)(v:G→ℝ)(τ:G→ℝ)(K B:ℝ)
    (hB:0≤B)(hM:∀x,∑y:G,|M x y|≤τ x*K)(hv:∀x,|v x|≤B)(x:G):
    |(M*ᵥv) x|≤τ x*(K*B):=by
  unfold Matrix.mulVec dotProduct
  calc
    _≤∑y:G,|M x y*v y|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑y:G,|M x y| * B:=Finset.sum_le_sum fun y _=>by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv y) (abs_nonneg _)
    _≤(τ x*K)*B:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hM x) hB
    _=_:=by ring

omit [DecidableEq G] in
theorem actual_matvec_move (M:Matrix G G ℝ)(v:G→ℝ)(d:G→G→ℝ)(τ:G→ℝ)
    (ρ T K B:ℝ)(hB:0≤B)(hτ:∀x,0≤τ x)(hT:0≤T)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (hM:∀x,∑y:G,weightAbs d ρ M x y≤K)(hv:∀x,|v x|≤τ x*B)(x:G):
    |(M*ᵥv) x|≤τ x*(T*K*B):=by
  unfold Matrix.mulVec dotProduct
  calc
    _≤∑y:G,|M x y*v y|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑y:G,τ x*T*weightAbs d ρ M x y*B:=by
      apply Finset.sum_le_sum
      intro y _
      rw [abs_mul]
      have h:=mul_le_mul_of_nonneg_right (hmove x y) hB
      have hp:=mul_le_mul_of_nonneg_left ((hv y).trans h) (abs_nonneg (M x y))
      exact hp.trans_eq (by unfold weightAbs;ring)
    _=(τ x*T*(∑y:G,weightAbs d ρ M x y))*B:=by rw [Finset.mul_sum,Finset.sum_mul]
    _≤_:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM x) (mul_nonneg (hτ x) hT)) hB).trans_eq (by ring)

omit [DecidableEq G] in
theorem actual_matvec_plain_of_weight (M:Matrix G G ℝ)(v:G→ℝ)(d:G→G→ℝ)
    (ρ K B:ℝ)(hρ:0≤ρ)(hB:0≤B)
    (hd:∀x y,0≤d x y)(hM:∀x,∑y:G,weightAbs d ρ M x y≤K)(hv:∀x,|v x|≤B)(x:G):
    |(M*ᵥv) x|≤K*B:=by
  apply actualRowVectorBound M v K B hB _ hv x
  intro x
  exact (Finset.sum_le_sum fun y _=>le_mul_of_one_le_right (abs_nonneg (M x y))
    (Real.one_le_exp (mul_nonneg hρ (hd x y)))).trans (hM x)

theorem actual_mean_residual_rare_price
    (A:ℝ→Matrix G G ℝ)(D:Matrix G G ℝ)(v:ℝ→G→ℝ)(v':G→ℝ)
    (O:NativeWindowRoster G)(s:ℝ)
    (hA:∀x y,HasDerivAt (fun t=>A t x y) (D x y) s)
    (hv:∀x,HasDerivAt (fun t=>v t x) (v' x) s)
    (hpos:∀ᶠt in 𝓝 s,(A t).PosDef)
    (d:G→G→ℝ)(τ:G→ℝ)(ρ T a e q a' e' q' V V':ℝ)
    (hρ:0≤ρ)(hT:0≤T)(he:0≤e)(hq:0≤q)(he':0≤e')(hq':0≤q')
    (hV:0≤V)(hV':0≤V')(hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (hAc:∀x,∑y:G,weightAbs d ρ (A s) x y≤a)
    (hEc:∀x,∑y:G,weightAbs d ρ (actualDefect (A s) O 0)ᵀ x y≤e)
    (hQc:∀x,∑y:G,weightAbs d ρ (A s)⁻¹ x y≤q)
    (hDc:∀x,∑y:G,|D x y|≤τ x*a')
    (hDEc:∀x,∑y:G,|(actualDefectJet (A s) D O 0)ᵀ x y|≤τ x*e')
    (hDQc:∀x,∑y:G,|(-((A s)⁻¹*D*(A s)⁻¹)) x y|≤τ x*q')
    (hvc:∀x,|v s x|≤V)(hDvc:∀x,|v' x|≤τ x*V')(x:G):
    |actualMeanResidualJet (A s) D O (v s) v' x|≤
      τ x*(a'*e*q*V + T*a*e'*q*V + T^2*a*e*q'*V + T^3*a*e*q*V'):=by
  let E:=(actualDefect (A s) O 0)ᵀ
  let E':=(actualDefectJet (A s) D O 0)ᵀ
  let Q:=(A s)⁻¹
  let Q':=-(Q*D*Q)
  have hQV:∀x,|(Q*ᵥv s) x|≤q*V:=
    actual_matvec_plain_of_weight Q (v s) d ρ q V hρ hV hd hQc hvc
  have hEQV:∀x,|(E*ᵥ(Q*ᵥv s)) x|≤e*(q*V):=
    actual_matvec_plain_of_weight E _ d ρ e (q*V) hρ (by positivity) hd hEc hQV
  have h1:=actual_matvec_marked D _ τ a' (e*(q*V)) (by positivity) hDc hEQV x
  have hE'V:∀x,|(E'*ᵥ(Q*ᵥv s)) x|≤τ x*(e'*(q*V)):=
    actual_matvec_marked E' _ τ e' (q*V) (by positivity) hDEc hQV
  have h2:=actual_matvec_move (A s) _ d τ ρ T a (e'*(q*V)) (by positivity) hτ hT hmove hAc hE'V x
  have hQ'V:∀x,|(Q'*ᵥv s) x|≤τ x*(q'*V):=
    actual_matvec_marked Q' _ τ q' V hV hDQc hvc
  have hEQ'V:∀x,|(E*ᵥ(Q'*ᵥv s)) x|≤τ x*(T*e*(q'*V)):=
    actual_matvec_move E _ d τ ρ T e (q'*V) (by positivity) hτ hT hmove hEc hQ'V
  have h3:=actual_matvec_move (A s) _ d τ ρ T a (T*e*(q'*V)) (by positivity) hτ hT hmove hAc hEQ'V x
  have hQV':∀x,|(Q*ᵥv') x|≤τ x*(T*q*V'):=
    actual_matvec_move Q v' d τ ρ T q V' hV' hτ hT hmove hQc hDvc
  have hEQV':∀x,|(E*ᵥ(Q*ᵥv')) x|≤τ x*(T*e*(T*q*V')):=
    actual_matvec_move E _ d τ ρ T e (T*q*V') (by positivity) hτ hT hmove hEc hQV'
  have h4:=actual_matvec_move (A s) _ d τ ρ T a (T*e*(T*q*V')) (by positivity) hτ hT hmove hAc hEQV' x
  rw [actual_mean_residual_derivative_rare_identity A D v v' O s hA hv hpos x]
  change |-(((D*E+A s*E')*Q+A s*E*Q')*ᵥv s+(A s*E*Q)*ᵥv') x|≤_
  simp only [abs_neg,Matrix.add_mul,Matrix.add_mulVec,←Matrix.mulVec_mulVec,Pi.add_apply]
  calc
    _≤(τ x*(a'*(e*(q*V)))+τ x*(T*a*(e'*(q*V)))+
      τ x*(T*a*(T*e*(q'*V))))+τ x*(T*a*(T*e*(T*q*V'))):=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)
    _=_:=by ring

end XuGap.OriginalActualMeanResidualRootBudget432
#print axioms XuGap.OriginalActualMeanResidualRootBudget432.actual_matvec_marked
#print axioms XuGap.OriginalActualMeanResidualRootBudget432.actual_matvec_move
#print axioms XuGap.OriginalActualMeanResidualRootBudget432.actual_matvec_plain_of_weight
#print axioms XuGap.OriginalActualMeanResidualRootBudget432.actual_mean_residual_rare_price
