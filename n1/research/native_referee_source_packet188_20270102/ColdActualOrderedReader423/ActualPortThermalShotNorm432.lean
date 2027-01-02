import ActualPortThermalReservoirExact432
import ActualPortThermalLegNorm432
/-! True native nextX/shot norm from the genuine paired unitary
reservoir and complete CAR legs. Price is polynomial in native
one-particle index cardinality, not dimension of the Fock space. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1200000
variable {n:Type*}[Fintype n][LinearOrder n][Nonempty n]
theorem actualPortThermalNextXNorm432(P C Y:Op n)(hP:IsStarProjection P)
    (hPC:P*C=C*cc P)(hCC:C*star C=1)(hCC':star C*C=1):
    ‖nextX P C Y‖≤(Fintype.card n:ℝ)^2*‖Y‖^2:=by
  obtain ⟨hs,hr,hd,hw⟩:=actualPortThermalReservoirExact432 P C hP hPC hCC hCC'
  have hCn:‖C‖=1:=by
    have h:=CStarRing.norm_star_mul_self (x:=C)
    rw [hCC',norm_one] at h
    nlinarith [norm_nonneg C]
  have hR:‖reserve P C‖≤1:=by
    rw [hr]
    exact (norm_mul_le ..).trans ((mul_le_mul (by rw [norm_star,hCn]) (IsStarProjection.norm_le P hP) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hW:‖weldB P C‖≤1:=by
    rw [hw]
    exact (norm_mul_le ..).trans ((mul_le_mul (IsStarProjection.norm_le _ hP.one_sub) (by rw [hCn]) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hT:‖Yᵀ‖=‖Y‖:=by rw [←YM.CF.Scroll.norm_cc Yᵀ,show cc Yᵀ=star Y from rfl,norm_star]
  have hDT:‖(cc Y)ᵀ‖=‖Y‖:=by rw [ccT,norm_star]
  have hTriple(A R B:Op n)(ha:‖A‖=‖Y‖)(hr:‖R‖≤1)(hb:‖B‖=‖Y‖):
      ‖A*R*B‖≤‖Y‖^2:=by
    calc
      _≤‖A*R‖*‖B‖:=norm_mul_le ..
      _≤(‖A‖*‖R‖)*‖B‖:=mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _)
      _≤(‖Y‖*1)*‖Y‖:=by rw [ha,hb];gcongr
      _=_:=by ring
  have hD:=hTriple (cc Y) (reserve P C) (cc Y)ᵀ (YM.CF.Scroll.norm_cc _) hR hDT
  have hW':=hTriple Y (weldB P C) Yᵀ rfl hW hT
  have hf:∀i,‖hideF P i‖≤1:=fun i=>(actualPortThermalHideSeekNorm432 P hP i).1
  have hg:∀i,‖seekF P i‖≤1:=fun i=>(actualPortThermalHideSeekNorm432 P hP i).2
  have hD':=actualPortThermalDyadNorm432 (cc Y*reserve P C*(cc Y)ᵀ) _ _ hf hf
  have hW'':=actualPortThermalDyadNorm432 (Y*weldB P C*Yᵀ) _ _ hg hg
  unfold nextX inning
  rw [hd,mul_zero,zero_mul,Matrix.transpose_zero]
  have hzero(f g:FN n):dyad (0:Op n) f g=0:=by simp [dyad]
  rw [hzero,hzero,add_zero,sub_zero,norm_smul,norm_inv]
  norm_num
  -- Keep the actual dyads opaque after zeroing the off-diagonal drift.
  change (1/2:ℝ)*‖dyad (cc Y*reserve P C*(cc Y)ᵀ) (hideF P) (hideF P)+
    dyad (Y*weldB P C*Yᵀ) (seekF P) (seekF P)‖≤_
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  have a:=hD'.trans (mul_le_mul_of_nonneg_left hD (sq_nonneg _))
  have b:=hW''.trans (mul_le_mul_of_nonneg_left hW' (sq_nonneg _))
  nlinarith
theorem actualPortThermalShotNorm432(H C:Op n)(hH:Safe H)(hPC:projector H*C=C*cc (projector H))
    (hCC:C*star C=1)(hCC':star C*C=1)(u:ℝ)(hu:0≤u):
    ‖shot H C u‖≤(Fintype.card n:ℝ)^2*Real.exp (-u):=by
  unfold shot
  apply (actualPortThermalNextXNorm432 _ _ _ hH.projection hPC hCC hCC').trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  calc
    _≤(Real.exp (-u/2))^2:=(sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).2 (slows hH u hu)
    _=_:=by rw [pow_two,←Real.exp_add]; congr 1;ring
end
end Paper
#print axioms Paper.actualPortThermalNextXNorm432
#print axioms Paper.actualPortThermalShotNorm432
