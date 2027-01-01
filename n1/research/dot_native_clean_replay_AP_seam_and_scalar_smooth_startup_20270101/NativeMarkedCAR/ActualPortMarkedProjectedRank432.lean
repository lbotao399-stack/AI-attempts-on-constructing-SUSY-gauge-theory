import ActualPortCreationVacInjective432
import ActualPortPairWaveProjectionDegree432
/-! The actual exterior polynomial of P C Pᵀ has no power above
rank(P). Its selected homogeneous rank term maps exactly into the
literal native filled determinant line. This is undivided and does not
assume overlap invertibility or equal reference rank. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 700000

theorem actualPortCreationVacFormPower432(C:Op n)(k:ℕ):
    actualPortCreationVac432 (actualPortGrassForm432 C^k)=acts (coupl C^k) (vacuum n):=by
  unfold actualPortCreationVac432
  change acts (actualPortCreationAlg432 (actualPortGrassForm432 C^k)) (vacuum n)=_
  rw [map_pow,actualPortCreationForm432]

theorem actualPortCouplPowerCov432(P C:Op n)(k:ℕ):
    acts (quant P) (acts (coupl C^k) (vacuum n))=acts (coupl (P*C*Pᵀ)^k) (vacuum n):=by
  have h:SemiconjBy (quant P) (coupl C) (coupl (P*C*Pᵀ)):=coupl_cov P C
  rw [←act_mul,(h.pow_right k).eq,act_mul,quant_vac]

theorem actualPortMarkedProjectedPowerZero432(P C:Op n)(hP:IsStarProjection P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(k:ℕ)(hk:r<2*k):actualPortGrassForm432 (P*C*Pᵀ)^k=0:=by
  apply actualPortCreationVacZero432
  rw [actualPortCreationVacFormPower432]
  apply PiLp.ext
  intro t
  by_cases ht:r<t.card
  · rw [←actualPortCouplPowerCov432]
    exact actualPortQuantProjectionUpperZero432 P hP r hr _ t ht
  · exact pow_degree _ _ t (by omega)

theorem actualPortSelectorOnDegree432(d r:ℕ)(w:Wave n)(h:Degree d w):
    acts (selector n r) w=if d=r then w else 0:=by
  apply PiLp.ext
  intro t
  rw [selector,cut_apply]
  by_cases hd:d=r
  · subst r
    rw [if_pos rfl]
    by_cases ht:t.card=d
    · rw [if_pos (by simp [ht])]
    · rw [if_neg (by simp [ht]),h t ht]
  · rw [if_neg hd]
    by_cases ht:t.card=r
    · rw [if_pos (by simp [ht]),h t (by omega)]
      rfl
    · rw [if_neg (by simp [ht])]
      rfl

def actualPortProjectedGrassTop432(P C:Op n)(r:ℕ):actualPortGrass432 n:=
  ∑k∈range (Fintype.card n+1),if k*2=r then (k.factorial:ℂ)⁻¹•actualPortGrassForm432 (P*C*Pᵀ)^k else 0

theorem actualPortMarkedProjectedTopFilled432(P C:Op n)(hP:IsStarProjection P)
    (r:ℕ)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n):
    actualPortCreationVac432 (actualPortProjectedGrassTop432 P C r)=filled P C:=by
  unfold actualPortProjectedGrassTop432 filled
  rw [map_sum,actualPortLineIsGradeQuant432 P hP r hr hcap,act_mul,pair_cov,pairWave,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [actualPortSelectorOnDegree432 (k*2) r _ (term_degree _ _)]
  by_cases h:k*2=r
  · rw [if_pos h,if_pos h,map_smul,actualPortCreationVacFormPower432]
    rfl
  · rw [if_neg h,if_neg h,map_zero]
end
end Paper
#print axioms Paper.actualPortMarkedProjectedPowerZero432
#print axioms Paper.actualPortMarkedProjectedTopFilled432
