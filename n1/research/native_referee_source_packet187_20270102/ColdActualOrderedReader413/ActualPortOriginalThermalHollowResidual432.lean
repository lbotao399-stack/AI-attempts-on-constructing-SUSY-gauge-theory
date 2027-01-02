import ActualPortSeaTankRead432
import ActualPortHollowFullTank432
import YM.CF.Fock.Glacier
/-! Same original scalar retained as projection onto actual relative
Sea. If full marked native law equals the actual common scalar
times physical packed heat vector, its hollow discrepancy is
exactly the orthogonal complement of that vector; no V logarithm
smallness is needed. Explicit literal shot, genuine Safe, and actual
common scalar remain. -/
namespace Paper
open YM YM.CF YM.CF.Fock YM.CF.Pastry YM.CF.Scree Matrix Finset NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1300000
variable {n:Type*}[Fintype n][LinearOrder n][Nonempty n]
theorem actualPortThermalHollowState432(H C:Op n)(hH:Safe H)(hC:Cᵀ= -C)
    (hI:IsUnit (stage (projector H) C))(hn:‖filled (projector H) C‖=1)(u:ℝ)(α:ℂ)
    (V:ribbon n)
    (hfull:acts (tank (projector H) (exp V)) (filled (projector H) C)=
      α • acts (quant (grow H u)) (pairWave C)):
    let p:=filled (projector H) C
    let w:=acts (exp (shot H C u)-1) p
    acts (tank (projector H) (exp V)) p-acts (tank (projector H) (exp (hollow (pane V)))) p=
      (α*flight H u) • (w-inner ℂ p w • p):=by
  intro p w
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
  have hW:tank (projector H) (exp (hollow (pane V)))=Complex.exp (pane V) • (1:FC n):=by
    rw [show hollow (pane V)=hollow (pane V)+(0:ribbon n) by simp,tank_eq _ _ hP,expReal,map_zero,exp_zero]
  rw [hheat,hW,act_smul,act_one,hscalar']
  simp only [smul_add,add_smul,mul_smul,one_smul,smul_sub]
  abel
theorem actualPortThermalHollowNorm432(H C:Op n)(hH:Safe H)(hC:Cᵀ= -C)
    (hI:IsUnit (stage (projector H) C))(hn:‖filled (projector H) C‖=1)(u:ℝ)(α:ℂ)
    (V:ribbon n)
    (hfull:acts (tank (projector H) (exp V)) (filled (projector H) C)=
      α • acts (quant (grow H u)) (pairWave C)):
    let p:=filled (projector H) C
    ‖acts (tank (projector H) (exp V)) p-acts (tank (projector H) (exp (hollow (pane V)))) p‖≤
      2*‖α*flight H u‖*‖exp (shot H C u)-1‖:=by
  intro p
  have hs:=actualPortThermalHollowState432 H C hH hC hI hn u α V hfull
  dsimp only at hs
  rw [hs,norm_smul]
  let w:=acts (exp (shot H C u)-1) p
  have hw:‖w‖≤‖exp (shot H C u)-1‖:=by
    have h:=ContinuousLinearMap.le_opNorm (acts ((exp (shot H C u)-1):FC n)) p
    rw [show ‖acts ((exp (shot H C u)-1):FC n)‖=‖exp (shot H C u)-1‖ from Matrix.l2_opNorm_toEuclideanCLM _] at h
    rw [show ‖p‖=1 from hn,mul_one] at h
    exact h
  have hwt:‖inner ℂ p w • p‖≤‖w‖:=by
    rw [norm_smul,show ‖p‖=1 from hn,mul_one]
    simpa [show ‖p‖=1 from hn] using (norm_inner_le_norm p w)
  calc
    _≤‖α*flight H u‖*(‖w‖+‖inner ℂ p w • p‖):=mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left (add_le_add hw (hwt.trans hw)) (norm_nonneg (α*flight H u))]
end
end Paper
#print axioms Paper.actualPortThermalHollowState432
#print axioms Paper.actualPortThermalHollowNorm432
