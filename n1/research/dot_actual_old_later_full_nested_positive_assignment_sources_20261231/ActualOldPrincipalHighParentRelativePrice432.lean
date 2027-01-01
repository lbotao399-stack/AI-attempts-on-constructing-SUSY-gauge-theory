import ActualOldCenteredParentFiberCard432
import ActualOldPrincipalHighBasisRelativePrice432

/-! Real original Inherited §2 highest-degree principal row:
relative r_L≤C L^-3/2 per true fine letter, at least four
physical slots -> L^-6, actual ordinary centered parent
fiber ≤L^4 -> L^-2 per coarse anchor. No scalar or two-leg
cancellation inferred, no all-role estimate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldPrincipalHighParentPrice432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(y:NativeSite m)
    (q η:ℝ)(hq:0≤q)(hη:0≤η)
    (price:{x:Site n // nativeCenteredParent (m:=m) L x=y}→ℝ)
    (hPrice:∀x,price x≤q^4*η):
    (∑x,price x)≤(L:ℝ)^4*q^4*η:=by
  calc
    _≤∑x:{x:Site n // nativeCenteredParent (m:=m) L x=y},q^4*η:=
      Finset.sum_le_sum fun x _=>hPrice x
    _=(Fintype.card {x:Site n // nativeCenteredParent (m:=m) L x=y}:ℝ)*(q^4*η):=by
      simp
    _≤_:=by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg hq _) hη)
      exact_mod_cast actualOldCenteredParentFiberCard432 L hL hn y

theorem actualOldPrincipalHighParentL2Price432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(y:NativeSite m)
    (C η:ℝ)(hC:0≤C)(hη:0≤η)
    (price:{x:Site n // nativeCenteredParent (m:=m) L x=y}→ℝ)
    (hPrice:∀x,price x≤(C/((L:ℝ)*Real.sqrt L))^4*η):
    (∑x,price x)≤C^4*η/(L:ℝ)^2:=by
  have hL0:0<(L:ℝ):=by exact_mod_cast hL
  have hs:0<Real.sqrt (L:ℝ):=Real.sqrt_pos.2 hL0
  have h:=actualOldPrincipalHighParentPrice432 L hL hn y
    (C/((L:ℝ)*Real.sqrt L)) η (by positivity) hη price hPrice
  refine h.trans_eq ?_
  have hsq:Real.sqrt (L:ℝ)^2=(L:ℝ):=Real.sq_sqrt hL0.le
  field_simp [hL0.ne',hs.ne']
  nlinarith [congrArg (fun x:ℝ=>x^2) hsq]

/-- Original contracted two-letter branch: both pair slots
internal, relative b/h² ≤ L^-5 by the original stronger
h choice. The complete assignment receiver may cost 4,
a fixed constant. Real parent multiplicity L^4 leaves L^-1. -/
theorem actualOldPrincipalPairOnlyParentL1Price432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(y:NativeSite m)
    (h b η:ℝ)(hh:0<h)(hb:0≤b)(hη:0≤η)
    (hPair:b/h^2≤(L:ℝ)⁻¹^5)
    (price:{x:Site n // nativeCenteredParent (m:=m) L x=y}→ℝ)
    (hPrice:∀x,price x≤4*(b/h^2)*η):
    (∑x,price x)≤4*η/(L:ℝ):=by
  have hL0:0<(L:ℝ):=by exact_mod_cast hL
  have h0:0≤4*(b/h^2)*η:=by positivity
  calc
    _≤∑x:{x:Site n // nativeCenteredParent (m:=m) L x=y},4*(b/h^2)*η:=
      Finset.sum_le_sum fun x _=>hPrice x
    _=(Fintype.card {x:Site n // nativeCenteredParent (m:=m) L x=y}:ℝ)*(4*(b/h^2)*η):=by
      simp
    _≤(L:ℝ)^4*(4*(b/h^2)*η):=
      mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldCenteredParentFiberCard432 L hL hn y) h0
    _≤(L:ℝ)^4*(4*((L:ℝ)⁻¹^5)*η):=by
      gcongr
    _=_:=by field_simp [hL0.ne'];ring

end
end Step17Source.Occupied.Marked
