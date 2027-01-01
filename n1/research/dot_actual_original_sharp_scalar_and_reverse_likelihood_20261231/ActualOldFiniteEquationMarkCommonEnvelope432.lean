import ActualOldRawEquationCommonGeometryEnvelope432
import ActualOldFirstFinitePhysicalRawRoster432

/-! Literal actual finite old equation marks and a per-label
common positive coefficient envelope independent of chosen
physical U. Keeping the source x, actual grouped labels and
true local triple/charge support: no supremum over signed
whole coefficients. Protected E1 leaf premise genuine.
Source only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n k J:ℕ}[NeZero n]

def actualOldFiniteDegree432(p:ActualOldFiniteGroupedLabel432 n k J):
    ActualOldFullGroupedDegreeLabel432 n k:=⟨(p.1.val,p.2.1),p.2.2⟩

theorem actualOldFiniteDegree_decode432(p:ActualOldFiniteGroupedLabel432 n k J):
    actualOldFullGroupedDegreeDecode432 (actualOldFiniteDegree432 p)=
      actualOldFiniteGroupedLabelDecode432 p:=rfl

def actualOldFiniteE1MarkCommonPrice432(h:ℝ)(x:Site n)
    (p:ActualOldFiniteE1Label432 n k J):ℝ:=
  (32/h)*actualOldGroupedSignCommonGeometryPrice432 x p.2.2.1.1
    (actualOldFiniteDegree432 p.2.2.2)

theorem actualOldFiniteE1MarkCommonPrice_bound432
    (β h t:ℝ)(hh:0<h)(ht:0<t)(U:Config n)(x:Site n)(α:Fin 2)
    (p:ActualOldFiniteE1Label432 n k J)
    (hLeaf:∀ρ σ q:Fin 4,‖holonomy U x (cloverLeaves ρ σ q)-1‖≤t):
    ‖actualOldEquationPathCoeff β h t U x α (actualOldFiniteE1Equation432 p)‖≤
      actualOldFiniteE1MarkCommonPrice432 h x p:=by
  rcases p with ⟨a,b,i,d⟩
  have h:=actualOldE1GroupedRawWeightedPoint432 β h t hh ht U x α a b i
    (actualOldFiniteDegree432 d) hLeaf
  rw [actualOldFiniteDegree_decode432] at h
  have hP:=actualOldGroupedSignCommonGeometryPrice_bound432 U x i.1 (actualOldFiniteDegree432 d)
  have h' :=h.trans (mul_le_mul_of_nonneg_left hP (by norm_num))
  have hd:=div_le_div_of_nonneg_right h' hh.le
  simpa [actualOldFiniteE1MarkCommonPrice432,actualOldFiniteE1Equation432,div_eq_mul_inv,
    mul_comm,mul_left_comm,mul_assoc,hh.ne'] using hd

/-- Exact raw local coefficient price (physical h remains
here, before current exterior output weight) of trace, row,
ordered triple. Triple i must be local x, original j,l charge
factor retained as same sparse coefficient. -/
def actualOldFiniteE2EquationCommonPrice432(U0:Config n)(β h t:ℝ)(x:Site n):
    ActualOldFiniteE2EquationLabel432 n k J→ℝ
  | .inl (ν,a,b,q,d)=>
    (1/(β*h*t))*actualOldSiteStrikeCommonGeometryPrice432 U0 x ν q.1 q.1
      (actualOldFiniteDegree432 d)
  | .inr (.inl (ν,a,b,i,d))=>
    (2/(β*h*t))*actualOldSiteStrikeCommonGeometryPrice432 U0 x ν x i.1
      (actualOldFiniteDegree432 d)
  | .inr (.inr (ν,i,j,l,q,d))=>
    if i.1=x ∧ originalTripleChargeMinus i j q then
      (1/(β*h*t))*‖charge j l‖*actualOldSiteStrikeCommonGeometryPrice432 U0 x ν l.1 q.1
        (actualOldFiniteDegree432 d)
    else 0

theorem actualOldFiniteE2EquationCommonPrice_bound432
    (U U0:Config n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (x:Site n)(α:Fin 2)(p:ActualOldFiniteE2EquationLabel432 n k J):
    ‖actualOldEquationPathCoeff β h t U x α (actualOldFiniteE2Equation432 p)‖≤
      actualOldFiniteE2EquationCommonPrice432 U0 β h t x p:=by
  rcases p with ⟨ν,a,b,q,d⟩|⟨ν,a,b,i,d⟩|⟨ν,i,j,l,q,d⟩
  · have hs:=actualOldSiteStrikeCommonGeometryPrice_bound432 U U0 x ν a q.1 q.1 q.2 q.2
      (actualOldFiniteDegree432 d)
    have hw:=actualOldE2TraceRawWeightedPoint432 β h t hβ hh ht U x α ν a b q
      (actualOldFiniteDegree432 d) (actualOldGammaSpinEntryBound432 ν _ _)
    have hc:=hw.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [actualOldFiniteDegree_decode432] at hc
    unfold actualOldFiniteE2EquationCommonPrice432 actualOldFiniteE2Equation432
    have hd:=div_le_div_of_nonneg_right hc hh.le
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc,hh.ne'] using hd
  · have hs:=actualOldSiteStrikeCommonGeometryPrice_bound432 U U0 x ν a x i.1
      (originalMinusIndex b,a) i.2 (actualOldFiniteDegree432 d)
    have hw:=actualOldE2RowRawWeightedPoint432 β h t hβ hh ht U x α ν a b i
      (actualOldFiniteDegree432 d)
    have hc:=hw.trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [actualOldFiniteDegree_decode432] at hc
    unfold actualOldFiniteE2EquationCommonPrice432 actualOldFiniteE2Equation432
    have hd:=div_le_div_of_nonneg_right hc hh.le
    simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc,hh.ne'] using hd
  · by_cases hi:i.1=x ∧ originalTripleChargeMinus i j q
    · have hs:=actualOldSiteStrikeCommonGeometryPrice_bound432 U U0 x ν i.2.2 l.1 q.1 l.2 q.2
        (actualOldFiniteDegree432 d)
      have hw:=actualOldE2TripleRawWeightedPoint432 β h t hβ hh ht U x α ν i j l q
        (actualOldFiniteDegree432 d)
      have hc:=hw.trans (mul_le_mul_of_nonneg_left hs (by positivity :
        0≤h^2/(β*t)*‖charge j l‖))
      rw [actualOldFiniteDegree_decode432] at hc
      simp only [actualOldFiniteE2EquationCommonPrice432,hi,if_true,actualOldFiniteE2Equation432]
      have hh3:0<h^3:=by positivity
      have hd:=div_le_div_of_nonneg_right hc hh3.le
      simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc,pow_succ,hh.ne'] using hd
    · simp [actualOldFiniteE2EquationCommonPrice432,actualOldFiniteE2Equation432,
        actualOldEquationPathCoeff,hi]

end
end XuGap.ActualMicroscopicRowsU01
