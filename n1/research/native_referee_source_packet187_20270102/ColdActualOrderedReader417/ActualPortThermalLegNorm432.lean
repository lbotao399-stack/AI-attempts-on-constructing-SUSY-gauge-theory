import YM.CF.Fock.Glacier
import YM.CF.Sedge.Craft
import YM.CF.Scroll.Loma
/-! Exact native CAR leg norm and dyad price independent of fermion
configuration. Donor norm proof same actual creation/removal. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 950000
variable {n:Type*}[Fintype n][LinearOrder n][Nonempty n]
theorem actualPortThermalCARCreationRemovalNorm432(u:Ket n)(x:Wave n):
    let P:=acts (create u) x; let W:=acts (remove u) x; ‖P‖^2+‖W‖^2=‖u‖^2*‖x‖^2:=by
  intro P W
  let U:=create u
  let V:=remove u
  have hP:inner ℂ P P=inner ℂ x (acts (V*U) x):=by
    change inner ℂ (acts U x) (acts U x)=_
    rw [act_mul,←act_inner V x (acts U x),show star V=U from star_star _]
  have hW:inner ℂ W W=inner ℂ x (acts (U*V) x):=by
    change inner ℂ (acts V x) (acts V x)=_
    rw [act_mul,←act_inner U x (acts V x)]
  have he:inner ℂ P P+inner ℂ W W=((‖u‖^2*‖x‖^2:ℝ):ℂ):=by
    rw [hP,hW,←inner_add_right,←act_add]
    change inner ℂ x (acts (remove u*create u+create u*remove u) x)=_
    rw [car,act_smul,act_one,inner_smul_right]
    simp [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  have hr := congrArg (RCLike.re (K:=ℂ)) he
  rw [map_add,RCLike.re_ofReal_pow,RCLike.re_ofReal_pow] at hr
  change ‖P‖^2+‖W‖^2=Complex.re ((‖u‖^2*‖x‖^2:ℝ):ℂ) at hr
  simpa only [Complex.ofReal_re] using hr

theorem actualPortThermalCARCreedNorm432(b:Bool)(u:Ket n):‖creed b u‖≤‖u‖:=by
  suffices p:‖create u‖≤‖u‖ by cases b; exact p; exact (norm_star _).trans_le p
  rw [←Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro i
  have hp:=actualPortThermalCARCreationRemovalNorm432 u i
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg i))).1
  rw [mul_pow]
  exact le_of_le_of_eq (le_add_of_nonneg_right (sq_nonneg _)) hp


theorem actualPortThermalHideSeekNorm432(P:Op n)(hP:IsStarProjection P)(i:n):
    ‖hideF P i‖≤1 ∧ ‖seekF P i‖≤1:=by
  rw [hideF,seekF,prong_t,prong_p]
  have hn:‖basisKet i‖=1:=by simp [basisKet]
  have hA(A:Op n):‖acts A (basisKet i)‖≤‖A‖:=by
    have h:=ContinuousLinearMap.le_opNorm (acts A) (basisKet i)
    rwa [Matrix.l2_opNorm_toEuclideanCLM,hn,mul_one] at h
  constructor
  · exact (actualPortThermalCARCreedNorm432 true _).trans ((hA P).trans (IsStarProjection.norm_le P hP))
  · exact (actualPortThermalCARCreedNorm432 false _).trans ((hA (1-P)).trans (IsStarProjection.norm_le _ hP.one_sub))
theorem actualPortThermalDyadNorm432(A:Op n)(f g:FN n)
    (hf:∀i,‖f i‖≤1)(hg:∀i,‖g i‖≤1):
    ‖dyad A f g‖≤(Fintype.card n:ℝ)^2*‖A‖:=by
  unfold dyad
  calc
    _≤∑ i:n,‖∑ j:n,A i j • (f i*g j)‖:=norm_sum_le _ _
    _≤∑ i:n,∑ j:n,‖A i j • (f i*g j)‖:=sum_le_sum (fun i _=>norm_sum_le _ _)
    _≤∑ _i:n,∑ _j:n,‖A‖:=by
      apply sum_le_sum;intro i _
      apply sum_le_sum;intro j _
      rw [norm_smul]
      calc
        _≤‖A i j‖*(‖f i‖*‖g j‖):=mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg _)
        _≤‖A‖*(1*1):=mul_le_mul (norm_entry A i j) (mul_le_mul (hf i) (hg j) (norm_nonneg _) zero_le_one) (by positivity) (norm_nonneg _)
        _=_:=by ring
    _=_:=by simp [pow_two,Finset.sum_const,nsmul_eq_mul,mul_assoc]
end
end Paper
#print axioms Paper.actualPortThermalHideSeekNorm432
#print axioms Paper.actualPortThermalDyadNorm432
