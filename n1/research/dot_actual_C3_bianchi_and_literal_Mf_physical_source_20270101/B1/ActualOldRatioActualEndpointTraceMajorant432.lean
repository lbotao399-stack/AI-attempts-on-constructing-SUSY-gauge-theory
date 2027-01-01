import ActualSelectedRatioOccurrence432

/-! Actual original selected ratio endpoint TRACE majorant,
sharper than a uniform ambient-coordinate bound. Same true
ordered labels, repeated endpoints counted twice. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualRatioEndpointEnvelope851
  XuGap.ActualSelectedWindowMean851 XuGap.ActualPhysicalWindowResidual851 Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I G Γ:Type}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype Γ]
variable (A:Matrix G G ℝ)(O:NativeWindowRoster G)(src:G→ℝ)
variable (β:ℂ)(g:ℝ)(loc:I↪G)(lab:Γ↪RatioLabel G I)

def actualOldRatioLinearGate432 : RatioLabel G I→ℝ
  | .linear _=>1
  | .quadratic ..=>0

def actualOldRatioEndpointTraceConstant432:ℝ:=
  (1/2)*∑γ:Γ,actualOldRatioLinearGate432(lab γ)*
    (ratioPrice A O src β g loc (lab γ))^2

def actualOldRatioEndpointTraceDiag432(i:I):ℝ:=
  (1/2)*∑γ:Γ,endpointMult (ratioEndpoints(lab γ)) i*
    (ratioPrice A O src β g loc (lab γ))^2

theorem actualOldRatioEndpointTraceOne432(q:RatioLabel G I)(z:I→ℝ):
    ‖ratioExponent A O src β g loc z q‖≤
      (1/2)*(ratioPrice A O src β g loc q)^2*
        (actualOldRatioLinearGate432 q+
          ((ratioEndpoints q).map fun i=>(z i)^2).sum):=by
  cases q with
  | linear i=>
    simp only [ratioExponent,ratioEndpoints,ratioPrice,actualOldRatioLinearGate432,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.sum_cons,List.sum_nil,
      add_zero,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Real.sq_sqrt (norm_nonneg _)]
    have hz:|z i|≤(1/2)*(1+(z i)^2):=by
      nlinarith [sq_nonneg (|z i|-1),sq_abs (z i)]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (by ring)
  | quadratic i j x l=>
    simp only [ratioExponent,ratioEndpoints,ratioPrice,actualOldRatioLinearGate432,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.sum_cons,List.sum_nil,
      add_zero,zero_add,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      Real.sq_sqrt (norm_nonneg _)]
    have hz:|z i|*|z j|≤(1/2)*((z i)^2+(z j)^2):=by
      nlinarith [sq_nonneg (|z i|-|z j|),sq_abs (z i),sq_abs (z j)]
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left hz (norm_nonneg (ratioCoefficient A O src β g loc (.quadratic i j x l)))).trans_eq (by ring)

theorem actualOldRatioEndpointTraceExponentBound432(z:I→ℝ):
    (∑γ:Γ,‖ratioExponent A O src β g loc z (lab γ)‖)≤
      actualOldRatioEndpointTraceConstant432 A O src β g loc lab+
      ∑i:I,actualOldRatioEndpointTraceDiag432 A O src β g loc lab i*(z i)^2:=by
  calc
    _≤∑γ:Γ,(1/2)*(ratioPrice A O src β g loc (lab γ))^2*
      (actualOldRatioLinearGate432 (lab γ)+
        ((ratioEndpoints(lab γ)).map fun i=>(z i)^2).sum):=
      Finset.sum_le_sum fun γ _=>actualOldRatioEndpointTraceOne432 A O src β g loc (lab γ) z
    _=_:=by
      unfold actualOldRatioEndpointTraceConstant432 actualOldRatioEndpointTraceDiag432
      simp_rw [actualEndpointQuadratic,mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm (s:=(Finset.univ:Finset I))]
      congr 1
      · apply Finset.sum_congr rfl;intro γ _;ring
      · apply Finset.sum_congr rfl;intro γ _
        apply Finset.sum_congr rfl;intro i _;ring

theorem actualOldRatioEndpointTraceDiagPrice432
    (hSmall:∀γ:Γ,ratioPrice A O src β g loc (lab γ)≤1)(i:I):
    actualOldRatioEndpointTraceDiag432 A O src β g loc lab i≤
      (1/2)*selectedRatioRho A O src β g loc lab i:=by
  unfold actualOldRatioEndpointTraceDiag432 selectedRatioRho
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro γ _
  apply mul_le_mul_of_nonneg_left _ (endpointMult_nonneg _ _)
  have h:=mul_le_mul_of_nonneg_left (hSmall γ) (Real.sqrt_nonneg ‖ratioCoefficient A O src β g loc (lab γ)‖)
  simpa [pow_two,ratioPrice] using h

theorem actualOldRatioEndpointTraceSumPrice432
    (hSmall:∀γ:Γ,ratioPrice A O src β g loc (lab γ)≤1):
    (∑i:I,actualOldRatioEndpointTraceDiag432 A O src β g loc lab i)≤
      ∑γ:Γ,ratioPrice A O src β g loc (lab γ):=by
  calc
    _≤∑i:I,(1/2)*selectedRatioRho A O src β g loc lab i:=
      Finset.sum_le_sum (fun i _=>actualOldRatioEndpointTraceDiagPrice432 A O src β g loc lab hSmall i)
    _=(1/2)*∑γ:Γ,(∑i:I,endpointMult (ratioEndpoints(lab γ)) i)*
      ratioPrice A O src β g loc (lab γ):=by
      unfold selectedRatioRho
      rw [←Finset.mul_sum,Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _≤_:=by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro γ _
      have h:=selectedRatioEndpointMass (lab γ)
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) (by norm_num)).trans_eq (by ring)

end
end Step17Source.Occupied.Marked
