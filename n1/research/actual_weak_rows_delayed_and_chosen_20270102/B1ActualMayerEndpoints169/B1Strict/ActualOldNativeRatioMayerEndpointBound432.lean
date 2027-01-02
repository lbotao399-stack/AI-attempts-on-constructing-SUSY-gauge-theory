import ActualOldNativeRatioOccurrenceCore432
/-! Actual original ratio Mayer times full endpoint squares price.
No bound on held z. The rare coefficient price b=sqrt |a| is split
once; every endpoint occurrence INCLUDING repeated endpoint counts. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851
open scoped Matrix BigOperators
noncomputable section
theorem actualOldNativeComplexMayerBound432(x:ℂ):
    ‖Complex.exp x-1‖≤2*‖x‖*Real.exp ‖x‖:=by
  by_cases h:‖x‖≤1
  · exact (Complex.norm_exp_sub_one_le h).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (norm_nonneg _)))
  · have hx:1≤‖x‖:=le_of_lt (lt_of_not_ge h)
    have he:‖Complex.exp x-1‖≤Real.exp ‖x‖+1:=by
      have h0:=norm_sub_le (Complex.exp x) 1
      rw [Complex.norm_exp,norm_one] at h0
      exact h0.trans (add_le_add (Real.exp_le_exp.mpr (Complex.re_le_norm x)) le_rfl)
    calc
      _≤2*Real.exp ‖x‖:=by linarith [Real.one_le_exp (norm_nonneg x)]
      _≤_:=by nlinarith [Real.exp_pos ‖x‖]

theorem actualOldNativeComplexMayerHalfPrice432(a v:ℂ)(h:‖a‖≤1):
    ‖Complex.exp (a*v)-1‖≤2*Real.sqrt ‖a‖*Real.exp (2*Real.sqrt ‖a‖*‖v‖):=by
  let b:=Real.sqrt ‖a‖
  have hb:0≤b:=Real.sqrt_nonneg _
  have hb2:b^2=‖a‖:=Real.sq_sqrt (norm_nonneg _)
  have hb1:b≤1:=by nlinarith
  have ha:‖a‖≤b:=by nlinarith
  have ht:0≤b*‖v‖:=mul_nonneg hb (norm_nonneg _)
  have hx:‖a*v‖≤b*‖v‖:=by rw [norm_mul];exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have hfactor:‖a*v‖≤b*Real.exp (b*‖v‖):=by
    rw [norm_mul,←hb2,pow_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b*‖v‖)]) hb
  calc
    _≤2*‖a*v‖*Real.exp ‖a*v‖:=actualOldNativeComplexMayerBound432 _
    _≤(2*(b*Real.exp (b*‖v‖)))*Real.exp (b*‖v‖):=
      mul_le_mul (mul_le_mul_of_nonneg_left hfactor (by norm_num)) (Real.exp_le_exp.mpr hx) (Real.exp_nonneg _) (by positivity)
    _=_:=by rw [show 2*b*‖v‖=b*‖v‖+b*‖v‖ by ring,Real.exp_add];ring

variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
theorem actualOldNativeRatioEndpointMonomialPrice432(z:I→ℝ)(l:RatioLabel G I):
    2*‖((ratioEndpoints l).map fun i=>(z i:ℂ)).prod‖≤1+(∑i∈(ratioEndpoints l).toFinset,((ratioEndpoints l).count i:ℝ)*(z i)^2):=by
  cases l with
  | linear i=>
    simp [ratioEndpoints,Complex.norm_real,Real.norm_eq_abs]
    nlinarith [sq_nonneg (|z i|-1),sq_abs (z i)]
  | quadratic i k x p=>
    by_cases hik:i=k
    · subst k
      simp [ratioEndpoints,norm_mul,Complex.norm_real,Real.norm_eq_abs,←sq_abs,pow_two]
      rw [abs_abs,sq_abs]
      nlinarith
    · simp [ratioEndpoints,hik,Ne.symm hik,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      nlinarith [sq_nonneg (|z i|-|z k|),sq_abs (z i),sq_abs (z k)]

theorem actualOldNativeRatioMayerEndpointBound432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(l:RatioLabel G I)
    (h:ratioPrice A O j β g loc l≤1):
    let b:=ratioPrice A O j β g loc l
    ‖Complex.exp (ratioExponent A O j β g loc z l)-1‖≤
      2*b*Real.exp (b*(1+∑i∈(ratioEndpoints l).toFinset,((ratioEndpoints l).count i:ℝ)*(z i)^2)):=by
  intro b
  let a:=ratioCoefficient A O j β g loc l
  let v:=((ratioEndpoints l).map fun i=>(z i:ℂ)).prod
  have hb:0≤b:=Real.sqrt_nonneg _
  have h1:‖a‖≤1:=by
    have he:b^2=‖a‖:=Real.sq_sqrt (norm_nonneg _)
    change b≤1 at h
    nlinarith
  have hh:=actualOldNativeComplexMayerHalfPrice432 a v h1
  change ‖Complex.exp (a*v)-1‖≤2*b*Real.exp (2*b*‖v‖) at hh
  have hp:=actualOldNativeRatioEndpointMonomialPrice432 z l
  change 2*‖v‖≤_ at hp
  exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hp hb])) (by positivity))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeComplexMayerBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeComplexMayerHalfPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioMayerEndpointBound432
