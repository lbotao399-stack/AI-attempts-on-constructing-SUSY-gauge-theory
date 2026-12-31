import ActualOldCommonEquationMarkGeometryMass432

/-! Complete literal finite raw mark roster COMMON geometry
price mass at physical h, before chosen chart and before
Wick. This uses exact finite label products and original
ordered three-letter length, not signed read or norm at a
single chart. Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n k J:ℕ}[NeZero n]

def actualOldFirstRawEquationWordDegree432
    (x:Site n)(p:ActualOldFiniteE2EquationLabel432 n k J):ℕ:=
  (actualOldEquationPathWord x (actualOldFiniteE2Equation432 p)).length

/-- Exact singleton/triple degree of literal true E2 label,
not independently assigned count. -/
theorem actualOldFirstRawEquationWordDegree_cases432
    (x:Site n)(p:ActualOldFiniteE2EquationLabel432 n k J):
    actualOldFirstRawEquationWordDegree432 x p=
      (match p with | .inl _=>1 | .inr (.inl _)=>1 | .inr (.inr _)=>3):=by
  rcases p with p|p|p
  · rcases p with ⟨ν,a,b,q,d⟩;rfl
  · rcases p with ⟨ν,a,b,i,d⟩;rfl
  · rcases p with ⟨ν,i,j,l,q,d⟩;rfl

/-- Common positive raw E2 per-label envelope multiplied
by its actual physical input degree h. For the triple this
is h³, not a second physical h normalization. -/
theorem actualOldFiniteE2CommonPriceWeightedTrace432
    (U0:Config n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (x:Site n)(ν:Fin 4)(a:Fin 3)(b:Fin 2)(q:Slot n)
    (d:ActualOldFiniteGroupedLabel432 n k J):
    h*actualOldFiniteE2EquationCommonPrice432 U0 β h t x (.inl (ν,a,b,q,d))=
      (1/(β*t))*actualOldSiteStrikeCommonGeometryPrice432 U0 x ν q.1 q.1
        (actualOldFiniteDegree432 d):=by
  unfold actualOldFiniteE2EquationCommonPrice432
  field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring

theorem actualOldFiniteE2CommonPriceWeightedRow432
    (U0:Config n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (x:Site n)(ν:Fin 4)(a:Fin 3)(b:Fin 2)(i:Slot n)
    (d:ActualOldFiniteGroupedLabel432 n k J):
    h*actualOldFiniteE2EquationCommonPrice432 U0 β h t x (.inr (.inl (ν,a,b,i,d)))=
      (2/(β*t))*actualOldSiteStrikeCommonGeometryPrice432 U0 x ν x i.1
        (actualOldFiniteDegree432 d):=by
  unfold actualOldFiniteE2EquationCommonPrice432
  field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring

/-- Every genuine internal charged partner has its same
one actual charge column coefficient. The local source i
is explicitly x; all nonlocal i are exactly zero by mask. -/
theorem actualOldFiniteE2CommonPriceWeightedTriple432
    (U0:Config n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (x:Site n)(ν:Fin 4)(i j l q:Slot n)
    (d:ActualOldFiniteGroupedLabel432 n k J):
    h^3*actualOldFiniteE2EquationCommonPrice432 U0 β h t x
      (.inr (.inr (ν,i,j,l,q,d)))=
      if i.1=x ∧ originalTripleChargeMinus i j q then
        (h^2/(β*t))*‖charge j l‖*
          actualOldSiteStrikeCommonGeometryPrice432 U0 x ν l.1 q.1
            (actualOldFiniteDegree432 d)
      else 0:=by
  unfold actualOldFiniteE2EquationCommonPrice432
  split
  · field_simp [hβ.ne',hh.ne',ht.ne'] <;> ring
  · simp

theorem actualOldFiniteE2CommonPriceWeightedTripleChargeSum432
    (U0:Config n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (x:Site n)(ν:Fin 4)(i l q:Slot n)
    (d:ActualOldFiniteGroupedLabel432 n k J):
    (∑j:Slot n,h^3*actualOldFiniteE2EquationCommonPrice432 U0 β h t x
      (.inr (.inr (ν,i,j,l,q,d))))≤
      (h^2/(β*t))*actualOldSiteStrikeCommonGeometryPrice432 U0 x ν l.1 q.1
        (actualOldFiniteDegree432 d):=by
  classical
  have hP:0≤actualOldSiteStrikeCommonGeometryPrice432 U0 x ν l.1 q.1
      (actualOldFiniteDegree432 d):=by
    unfold actualOldSiteStrikeCommonGeometryPrice432
    exact add_nonneg (actualOldRootedRotorPrice_nonneg432 U0 (x,ν) 0 l.1 q.1 _)
      (Finset.sum_nonneg fun c _=>actualOldRootedRotorPrice_nonneg432 U0 (retreat x ν,ν) 0 l.1 q.1 _)
  calc
    _≤∑j:Slot n,(h^2/(β*t))*‖charge j l‖*
      actualOldSiteStrikeCommonGeometryPrice432 U0 x ν l.1 q.1 (actualOldFiniteDegree432 d):=by
      apply Finset.sum_le_sum
      intro j _
      rw [actualOldFiniteE2CommonPriceWeightedTriple432 U0 β h t hβ hh ht]
      split
      · rfl
      · positivity
    _=_:=by rw [←Finset.sum_mul,←Finset.mul_sum,actualOldChargeColumnMass432];ring

end
end XuGap.ActualMicroscopicRowsU01
