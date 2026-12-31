import ActualOldFirstPhysicalRawCommonPrice432
import ActualOldFiniteEquationCommonMarkMass432

/-! Exact finite roster coordinate rebind for the physical
first raw common envelope. This is literal tuple/sigma
enumeration, no dropped numerical-zero label; true degree
is derived from actual word. Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n k J:ℕ}[NeZero n]

/-- Same actual finite E1 raw mark roster, reorganized by
the genuine grouped-degree count. The full slot is true
site×spin×color, no extra copy from nested sums. -/
theorem actualOldFiniteE1RosterSumRebind432
    (h t τ:ℝ)(x:Site n):
    (∑p:ActualOldFiniteE1Label432 n k J,
      h*actualOldFiniteE1ScaledCommonPrice432 h t τ x p)=
    ∑a:Fin 3,∑b:Fin 2,∑j:Fin (J+1),∑r:Fin k,
      ∑mid:Fin (j.val+1)→Site n,∑v:Site n,∑i:OldFermionFiber,
      h*((32*τ/(h*t))*actualOldGroupedSignCommonGeometryPrice432 x v
        ⟨(j.val,r),mid⟩):=by
  classical
  simp only [ActualOldFiniteE1Label432,ActualOldFiniteGroupedLabel432,
    Fintype.sum_prod_type,Fintype.sum_sigma,Slot,actualOldFiniteE1ScaledCommonPrice432,
    actualOldFiniteDegree432]
  simp only [Finset.sum_comm]

/-- True E2 trace finite tuple: q actual diagonal site and
fiber. Physical h degree one. -/
theorem actualOldFiniteE2TraceRosterSumRebind432
    (U0:Config n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)(x:Site n):
    (∑p:ActualOldFiniteE2TraceLabel432 n k J,
      h*actualOldFiniteE2EquationCommonPrice432 U0 β h t x (.inl p))=
    ∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,∑j:Fin (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j.val+1)→Site n,∑i:OldFermionFiber,
        (1/(β*t))*actualOldSiteStrikeCommonGeometryPrice432 U0 x ν v v ⟨(j.val,r),mid⟩:=by
  classical
  simp only [ActualOldFiniteE2TraceLabel432,ActualOldFiniteGroupedLabel432,
    Fintype.sum_prod_type,Fintype.sum_sigma,Slot]
  simp_rw [actualOldFiniteE2CommonPriceWeightedTrace432 U0 β h t hβ hh ht,
    actualOldFiniteDegree432]
  simp only [Finset.sum_comm]

theorem actualOldFiniteE2RowRosterSumRebind432
    (U0:Config n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)(x:Site n):
    (∑p:ActualOldFiniteE2TraceLabel432 n k J,
      h*actualOldFiniteE2EquationCommonPrice432 U0 β h t x (.inr (.inl p)))=
    ∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,∑j:Fin (J+1),∑r:Fin k,
      ∑mid:Fin (j.val+1)→Site n,∑v:Site n,∑i:OldFermionFiber,
        (2/(β*t))*actualOldSiteStrikeCommonGeometryPrice432 U0 x ν x v ⟨(j.val,r),mid⟩:=by
  classical
  simp only [ActualOldFiniteE2TraceLabel432,ActualOldFiniteGroupedLabel432,
    Fintype.sum_prod_type,Fintype.sum_sigma,Slot]
  simp_rw [actualOldFiniteE2CommonPriceWeightedRow432 U0 β h t hβ hh ht,
    actualOldFiniteDegree432]
  simp only [Finset.sum_comm]

/-- True ordered triple roster, actual local output i.site=x
is structural. Restrict that coordinate exactly; internal
j retains all true labels and actual charge factor until
its exact column sum-one bound. -/
theorem actualOldFiniteE2TripleRosterSumRebind432
    (U0:Config n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)(x:Site n):
    (∑p:ActualOldFiniteE2TripleLabel432 n k J,
      h^3*actualOldFiniteE2EquationCommonPrice432 U0 β h t x (.inr (.inr p)))=
    ∑ν:Fin 4,∑i:OldFermionFiber,∑j:Fin (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j.val+1)→Site n,∑w:Site n,
      ∑l:OldFermionFiber,∑q:OldFermionFiber,∑u:Slot n,
      h^3*actualOldFiniteE2EquationCommonPrice432 U0 β h t x
        (.inr (.inr (ν,(x,i),u,(v,l),(w,q),⟨j,r,mid⟩))) :=by
  classical
  simp only [ActualOldFiniteE2TripleLabel432,ActualOldFiniteGroupedLabel432,
    Fintype.sum_prod_type,Fintype.sum_sigma,Slot]
  -- move actual i.site to outermost finite sum, all others
  -- preserved. Outside actual x its common price is exactly0
  -- by literal original structural mask.
  simp only [Finset.sum_comm]
  rw [Finset.sum_eq_single x]
  · rfl
  · intro v _ hv
    simp [actualOldFiniteE2EquationCommonPrice432,hv]
  · simp

end
end XuGap.ActualMicroscopicRowsU01
