import ActualOldNormalizedConnectorGauge432
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Exact right-trivial predictor tangent covariance on actual
differentiable normalized connector germ. Only local equality
around zero and fixed endpoint group values are used. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section

theorem actualOldNormalizedConnectorRightTangentGauge432
    (Q Q':ℝ→Mat2)(u v:SU2)(d:Mat2)
    (hd:HasDerivAt Q d 0)
    (he:Q' =ᶠ[nhds 0] fun t=>fundamental u*Q t*fundamental v⁻¹):
    deriv Q' 0*star (Q' 0)=fundamental u*(deriv Q 0*star (Q 0))*fundamental u⁻¹:=by
  let T:Mat2→ₗ[ℝ]Mat2:={
    toFun:=fun A=>fundamental u*A*fundamental v⁻¹
    map_add':=by intro A B; noncomm_ring
    map_smul':=by intro a A; simp }
  let S:Mat2→L[ℝ]Mat2:=⟨T,LinearMap.continuous_of_finiteDimensional T⟩
  have hD:HasDerivAt (fun t=>S (Q t)) (S d) 0:=by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    have h:=hd.hasFDerivAt.isLittleOTVS
    have hh:=S.isBigOTVS_comp (f:=fun t:ℝ=>Q t-Q 0-(ContinuousLinearMap.toSpanSingleton ℝ d) (t-0))
      (l:=nhds (0:ℝ))
    simpa [Function.comp_def,map_sub,map_smul] using hh.trans_isLittleOTVS h
  have hd':HasDerivAt (fun t=>fundamental u*Q t*fundamental v⁻¹)
      (fundamental u*d*fundamental v⁻¹) 0:=hD
  have h0:=he.eq_of_nhds
  have hdQ':HasDerivAt Q' (fundamental u*d*fundamental v⁻¹) 0:=by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    refine hd'.hasFDerivAt.isLittleOTVS.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [he] with t ht
    rw [ht,h0]
  have hdval:deriv Q 0=d:=by
    unfold deriv
    rw [hd.hasFDerivAt.fderiv]
    simp
  have hdval':deriv Q' 0=fundamental u*d*fundamental v⁻¹:=by
    unfold deriv
    rw [hdQ'.hasFDerivAt.fderiv]
    simp
  rw [hdval,hdval',h0,star_mul,star_mul,←fund_inv,←fund_inv,inv_inv]
  rw [show fundamental u*d*fundamental v⁻¹*(fundamental v*(star (Q 0)*fundamental u⁻¹))=
      fundamental u*d*(fundamental v⁻¹*fundamental v)*star (Q 0)*fundamental u⁻¹ by noncomm_ring,
      actualOldFundProductInv432,mul_one]
  noncomm_ring

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNormalizedConnectorRightTangentGauge432
