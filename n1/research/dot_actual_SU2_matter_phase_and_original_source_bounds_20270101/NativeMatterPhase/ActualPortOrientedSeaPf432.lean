import ActualPortPairComplementTop432
import ActualPortGrassmannEvenGaussian432
import YM.CF.Fock.Reap
/-! Oriented equality of the full finite Pfaffian polynomial and the
actual occupied-sea amplitude, with a fixed reference pairing. No
configuration-dependent unit phase. Equal occupied rank is explicit. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators Topology
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 800000

theorem actualPortPairPolyExp432(C:Op n):actualPortPairPolyOperator432 C=exp (coupl C):=by
  rw [exp_eq_tsum ℂ]
  dsimp only
  rw [tsum_eq_sum (s:=range (Fintype.card n+1))]
  · rfl
  · intro k hk
    rw [coupl_nil C k (by simpa [mem_range] using hk),smul_zero]

theorem actualPortCouplAdd432(A L:Op n):coupl (L+A)=coupl L+coupl A:=by
  unfold coupl squareP
  simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib,smul_add]

theorem actualPortCouplCommute432(A L:Op n):Commute (coupl L) (coupl A):=by
  have h:=congrArg (actualPortCreationAlg432 (n:=n)) (actualPortGrassFormCommute432 L (actualPortGrassForm432 A)).eq
  change coupl L*coupl A=coupl A*coupl L
  simpa only [map_mul,actualPortCreationForm432] using h

theorem actualPortPairPolyAdd432(A L:Op n):
    acts (actualPortPairPolyOperator432 L) (pairWave A)=pairWave (L+A):=by
  letI : NormedAlgebra ℚ (FC n) := NormedAlgebra.restrictScalars ℚ ℂ (FC n)
  rw [actualPortPairPolyExp432,←stored A,←act_mul]
  rw [show exp (coupl L)*exp (coupl A)=exp (coupl L+coupl A) from (exp_add_of_commute (actualPortCouplCommute432 A L)).symm,←actualPortCouplAdd432,stored]

theorem actualPortFilledAboveBasis432(P C:Op n)(hP:IsStarProjection P)(s:Finset n)
    (hr:P.trace=(s.card:ℂ)):
    actualPortAboveAgree432 s (filled P C) ((filled P C).ofLp s • basisKet s):=by
  intro t ht
  by_cases h:t=s
  · subst t
    simp [basisKet,WithLp.ofLp_smul]
  · have hcard:s.card<t.card:=card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht,Ne.symm h⟩)
    rw [actualPortPairWaveProjectionTop432 P C hP s.card hr (card_le_univ _) t hcard.le,
      actualPortPairWaveProjectionUpperZero432 P C hP s.card hr t hcard]
    simp [basisKet,WithLp.ofLp_smul,h,Ne.symm h]

theorem actualPortOrientedPfCross432(P C L:Op n)(hP:IsStarProjection P)(s:Finset n)
    (hr:P.trace=(s.card:ℂ))(hL:∀i j,i∈s∨j∈s→L i j=0):
    pf (L+P*C*Pᵀ) univ * pf C s =
      pf (L+cutM s*C*(cutM s)ᵀ) univ * (filled P C).ofLp s:=by
  let Q:=cutM s
  let G:=actualPortPairPolyOperator432 L
  let z:ℂ:=(acts G (basisKet s)).ofLp univ
  have hp:pf (L+P*C*Pᵀ) univ=(filled P C).ofLp s*z:=by
    unfold pf
    rw [←actualPortPairPolyAdd432 (P*C*Pᵀ),actualPortComplementTopFilled432 P C L hP s hr hL]
    rw [actualPortPairPolyAboveAgree432 s L hL _ _ (actualPortFilledAboveBasis432 P C hP s hr) univ (subset_univ s)]
    simp [G,z,pf,act_smul,WithLp.ofLp_smul]
  have hq:pf (L+Q*C*Qᵀ) univ=pf C s*z:=by
    unfold pf
    rw [←actualPortPairPolyAdd432 (Q*C*Qᵀ),actualPortComplementTopFilled432 Q C L (cutM_idp s) s (trace_cut s) hL]
    rw [show filled Q C=pf C s • basisKet s by unfold Q filled; rw [cutLine,cut_oneAct];rfl]
    simp [G,z,pf,act_smul,WithLp.ofLp_smul]
  rw [hp,hq]
  ring

theorem actualPortOrientedPfSea432(P C L:Op n)(hP:IsStarProjection P)(s:Finset n)
    (hr:P.trace=(s.card:ℂ))(hL:∀i j,i∈s∨j∈s→L i j=0)
    (href:‖pf C s‖=1):
    pf (L+P*C*Pᵀ) univ =
      pf (L+cutM s*C*(cutM s)ᵀ) univ * inner ℂ (filled (cutM s) C) (filled P C):=by
  have h:=actualPortOrientedPfCross432 P C L hP s hr hL
  have hu:=scale_unit_self href
  have hi:inner ℂ (filled (cutM s) C) (filled P C)=star (pf C s)*(filled P C).ofLp s:=by
    rw [filled,cutLine,cut_oneAct,inner_smul_left,basis_inner]
    rfl
  rw [hi]
  calc
    _=pf (L+P*C*Pᵀ) univ*(pf C s*star (pf C s)):=by rw [mul_comm (pf C s),hu,mul_one]
    _=(pf (L+P*C*Pᵀ) univ*pf C s)*star (pf C s):=by ring
    _=_:=by rw [h];ring
end
end Paper
#print axioms Paper.actualPortPairPolyAdd432
#print axioms Paper.actualPortOrientedPfCross432
#print axioms Paper.actualPortOrientedPfSea432
