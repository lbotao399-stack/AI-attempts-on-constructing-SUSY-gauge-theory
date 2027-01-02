import ActualPortOriginalThermalHollowResidual432
/-! Relative hollow/full thermal error, same exact original scalar
exp(pane V). Unlike an independent gauge pressure lower bound,
the denominator here is the literally retained Sea projection.
No assertion that the physical shot estimate or fit is paid. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry YM.CF.Scree Matrix Finset NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][Nonempty n]
theorem actualPortThermalHollowRelative432(H C:Op n)(hH:Safe H)(hC:Cᵀ= -C)
    (hI:IsUnit (stage (projector H) C))(hn:‖filled (projector H) C‖=1)(u:ℝ)(α:ℂ)
    (V:ribbon n)
    (hfull:acts (tank (projector H) (exp V)) (filled (projector H) C)=
      α • acts (quant (grow H u)) (pairWave C))
    (δ:ℝ)(hδ:0≤δ)(hδ1:δ≤1/2)(hsmall:‖exp (shot H C u)-1‖≤δ):
    let p:=filled (projector H) C
    ‖acts (tank (projector H) (exp V)) p-acts (tank (projector H) (exp (hollow (pane V)))) p‖≤
      4*δ*‖Complex.exp (pane V)‖:=by
  intro p
  let w:=acts (exp (shot H C u)-1) p
  have hP:IsStarProjection (projector H):=hH.projection
  have hp:Sea (projector H) p:=by
    refine ⟨?_,hn⟩
    unfold p filled
    rw [←act_mul,(line_proj hP).isIdempotentElem.eq]
  have hscalar:inner ℂ p (acts (tank (projector H) (exp V)) p)=Complex.exp (pane V):=
    actualPortSeaTankExpRead432 hP hp V
  have hheat:acts (tank (projector H) (exp V)) p=
      (α*flight H u) • (p+w):=by
    rw [hfull,pushed hH hC hI,smul_smul]
    unfold w
    rw [act_sub,act_one]
    congr 1
    abel
  have hscalar':Complex.exp (pane V)=(α*flight H u)*(1+inner ℂ p w):=by
    rw [←hscalar,hheat,inner_smul_right,inner_add_right,inner_self_eq_norm_sq_to_K,hn]
    simp
  have hw:‖w‖≤δ:=by
    have h:=ContinuousLinearMap.le_opNorm (acts ((exp (shot H C u)-1):FC n)) p
    rw [show ‖acts ((exp (shot H C u)-1):FC n)‖=‖exp (shot H C u)-1‖ from Matrix.l2_opNorm_toEuclideanCLM _,
      show ‖p‖=1 from hn,mul_one] at h
    exact h.trans hsmall
  have hinner:‖inner ℂ p w‖≤δ:=(norm_inner_le_norm p w).trans (by rw [show ‖p‖=1 from hn,one_mul];exact hw)
  have hpos:(1/2:ℝ)≤‖(1:ℂ)+inner ℂ p w‖:=by
    have ht:=norm_sub_le ((1:ℂ)+inner ℂ p w) (inner ℂ p w)
    rw [add_sub_cancel_right,norm_one] at ht
    linarith
  have ha:‖α*flight H u‖≤2*‖Complex.exp (pane V)‖:=by
    rw [hscalar',norm_mul (α*flight H u) _]
    nlinarith [mul_le_mul_of_nonneg_left hpos (norm_nonneg (α*flight H u))]
  exact (actualPortThermalHollowNorm432 H C hH hC hI hn u α V hfull).trans (by
    have h:=mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num: (0:ℝ)≤2))
      hsmall (norm_nonneg _) (by positivity:0≤2*(2*‖Complex.exp (pane V)‖))
    convert h using 1 <;> ring)
end
end Paper
#print axioms Paper.actualPortThermalHollowRelative432
