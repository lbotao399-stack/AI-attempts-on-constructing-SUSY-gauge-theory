import ActualHistoryCumulativeExtraBoxPrice432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Actual prefix box lower on real principal momentum, using
the true centered finite digit average. No complex sinc
continuation or product of per-stage constants is assumed.
A uniform complex lower follows later from one Cauchy shrink. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualHistCenteredDigitHalf432 (n:ℕ)(j:Fin n):
    |(j.val:ℝ)-(((n-1)/2:ℕ):ℝ)|≤(n:ℝ)/2:=by
  have h1:(2*(j.val:ℕ):ℤ)-2*(((n-1)/2:ℕ):ℤ)≤n:=by omega
  have h2:-(n:ℤ)≤(2*(j.val:ℕ):ℤ)-2*(((n-1)/2:ℕ):ℤ):=by omega
  have hr1:(2:ℝ)*j.val-2*(((n-1)/2:ℕ):ℝ)≤n:=by exact_mod_cast h1
  have hr2:-(n:ℝ)≤(2:ℝ)*j.val-2*(((n-1)/2:ℕ):ℝ):=by exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem actualHistExpNegativeLinearLower432 (u:ℝ)(hu:0≤u)(hhalf:u≤1/2):
    Real.exp (-2*u)≤1-u:=by
  have hden:0<1+2*u:=by linarith
  have h:=Real.add_one_le_exp (2*u)
  rw [show -2*u=-(2*u) by ring,Real.exp_neg]
  calc
    _≤1/(1+2*u):=by
      rw [one_div]
      exact (inv_le_inv₀ (Real.exp_pos _) hden).mpr (by linarith)
    _≤_:=by
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg hu (show 0≤1-2*u by linarith)]

/-- One real coordinate, actual prefix n ≤ total P/3.
The lower decays quadratically in the true prefix ratio. -/
theorem actualHistPrincipalPrefixCoordLower432
    (n P:ℕ)(hn:0<n)(hP:0<P)(hsmall:3*n≤P)
    (z:ℝ)(hz:|z|≤3*Real.pi/2):
    Real.exp (-9*((n:ℝ)/(P:ℝ))^2)≤
      ‖actualHistBoxCoord432 n ((z:ℂ)/(P:ℂ))‖:=by
  have hnr:0<(n:ℝ):=by exact_mod_cast hn
  have hPr:0<(P:ℝ):=by exact_mod_cast hP
  have hsm:(3:ℝ)*n≤P:=by exact_mod_cast hsmall
  have hratio:(n:ℝ)/(P:ℝ)≤1/3:=(div_le_iff₀ hPr).mpr (by linarith)
  have hratio0:0≤(n:ℝ)/(P:ℝ):=by positivity
  let u:ℝ:=(9/2)*((n:ℝ)/(P:ℝ))^2
  have hu:0≤u:=by positivity
  have huHalf:u≤1/2:=by
    have h:=pow_le_pow_left₀ hratio0 hratio 2
    dsimp [u]; nlinarith
  have hc:∀j:Fin n,
      1-u≤Real.cos (((j.val:ℝ)-(((n-1)/2:ℕ):ℝ))*z/(P:ℝ)):=by
    intro j
    let t:=((j.val:ℝ)-(((n-1)/2:ℕ):ℝ))*z/(P:ℝ)
    have ht:|t|≤3*((n:ℝ)/(P:ℝ)):=by
      unfold t
      rw [abs_div,abs_of_pos hPr,abs_mul]
      apply (div_le_iff₀ hPr).mpr
      calc
        _≤((n:ℝ)/2)*6:=mul_le_mul (actualHistCenteredDigitHalf432 n j)
          (by linarith [Real.pi_lt_four]) (abs_nonneg _) (by positivity)
        _=_:=by field_simp; ring
    have hsq:=pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at hsq
    have hcos:=(Real.one_sub_sq_div_two_le_cos (x:=t))
    dsimp [u]
    nlinarith
  have hRe:1-u≤(actualHistBoxCoord432 n ((z:ℂ)/(P:ℂ))).re:=by
    unfold actualHistBoxCoord432
    rw [Complex.div_natCast_re,Complex.re_sum]
    apply (le_div_iff₀ hnr).mpr
    calc
      _=∑j:Fin n,(1-u):=by simp [nsmul_eq_mul,mul_comm]; ring
      _≤_:=by
        refine Finset.sum_le_sum (fun j _=>?_ )
        have h:=hc j
        simpa [Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.div_natCast_re,
          Complex.div_natCast_im,mul_div_assoc] using h
  calc
    _=Real.exp (-2*u):=by congr 1; dsimp [u]; ring
    _≤1-u:=actualHistExpNegativeLinearLower432 u hu huHalf
    _≤_:=hRe.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))

theorem actualHistPrincipalPrefixBoxLower432
    (n P:ℕ)(hn:0<n)(hP:0<P)(hsmall:3*n≤P)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    Real.exp (-36*((n:ℝ)/(P:ℝ))^2)≤‖histBox n (histScale P p)‖:=by
  change _≤‖∏i:Fin 4,actualHistBoxCoord432 n (p i/(P:ℂ))‖
  rw [norm_prod]
  have hprod:Real.exp (-36*((n:ℝ)/(P:ℝ))^2)=
      ∏i:Fin 4,Real.exp (-9*((n:ℝ)/(P:ℝ))^2):=by
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_nat_mul]
    apply congrArg Real.exp
    ring
  rw [hprod]
  apply Finset.prod_le_prod
  · intro i _; positivity
  · intro i _
    have hp:(p i)=((p i).re:ℂ):=by apply Complex.ext <;> simp [hr i]
    rw [hp]
    exact actualHistPrincipalPrefixCoordLower432 n P hn hP hsmall _ (hx i)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistPrincipalPrefixBoxLower432
