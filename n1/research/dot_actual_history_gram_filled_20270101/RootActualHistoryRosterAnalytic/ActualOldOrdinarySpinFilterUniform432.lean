import ActualOldOrdinarySpinFilterRoster432
import ActualHistoryCumulativeExtraBoxPrice432
import ActualHistoryAliasBoxDecay432
/-! True variable spin J−1 filter common-box upper on all actual
fine aliases. Prefix roster exact p227, finite mass ≤1, actual
common box upper and extra uniform price. Constants before history
depth; no independent assumed spin filter. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinarySpinRosterBoxUpper432(r:ActualHistBoxRoster432)
    (hW:ActualHistBoxRosterWidths432 r)(hO:r.width%2=1)(hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(l:HistAlias r.width)(η:ℝ)(hη:0≤η)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤η):
    ‖r.value (histAliasMomentum r.width p l)‖≤
      Real.exp (4*η)*(Real.exp η*actualHistAliasLineConstant432 η)^(4*r.J)*
        actualHistAliasWeight432 r.width r.J l:=by
  change ‖histBox r.width (histAliasMomentum r.width p l)^r.J*
    r.extraValue (histAliasMomentum r.width p l)‖≤_
  rw [norm_mul]
  have hCommon:=actualHistCommonBoxAliasDecay432 r.width r.J hO p l η hη hx hy
  have hExtra:‖r.extraValue (histAliasMomentum r.width p l)‖≤Real.exp (4*η):=
    (actualHistBoxRosterExtraAliasPrice432 r hW hM p l η hη hy).1
  calc
    _≤((Real.exp η*actualHistAliasLineConstant432 η)^(4*r.J)*actualHistAliasWeight432 r.width r.J l)*
        Real.exp (4*η):=
      mul_le_mul hCommon hExtra (norm_nonneg _) (by unfold actualHistAliasWeight432 actualHistAliasLineConstant432; positivity)
    _=_:=by ring

theorem actualOldOrdinarySpinFilterUniform432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (hA:ActualOldOrdinarySpinAdmitted432 (s::tail))
    (p:HistMomentum)(l:HistAlias (actualOldOrdinarySpinWidthLiteral432 (s::tail)))
    (η:ℝ)(hη:0≤η)(hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤η):
    ‖actualOldOrdinarySpinFilterLiteral432 (s::tail)
      (histAliasMomentum (actualOldOrdinarySpinWidthLiteral432 (s::tail)) p l)‖≤
      Real.exp (4*η)*(Real.exp η*actualHistAliasLineConstant432 η)^(4*(s.J-1))*
      actualHistAliasWeight432 (actualOldOrdinarySpinWidthLiteral432 (s::tail)) (s.J-1) l:=by
  let r:=actualOldOrdinarySpinRoster432 (s::tail)
  have hW:r.width=actualOldOrdinarySpinWidthLiteral432 (s::tail):=
    actualOldOrdinarySpinRosterWidth432 (s::tail)
  have hJ:r.J=s.J-1:=actualOldOrdinarySpinRosterOrder432 s tail
  rcases actualOldOrdinarySpinRosterExact432 (s::tail) hA with ⟨ho,hw,hm,hv⟩
  -- generalized width equality, exact actual alias cast
  let a:HistAlias r.width:=cast (congrArg HistAlias hW.symm) l
  have he:histAliasMomentum r.width p a=histAliasMomentum (actualOldOrdinarySpinWidthLiteral432 (s::tail)) p l:=by
    have hh:∀A B:ℕ,∀h:A=B,∀x:HistAlias B,
      histAliasMomentum A p (cast (congrArg HistAlias h.symm) x)=histAliasMomentum B p x:=by
      intro A B h x;subst B;rfl
    exact hh _ _ hW l
  have hwgt:actualHistAliasWeight432 r.width r.J a=
      actualHistAliasWeight432 (actualOldOrdinarySpinWidthLiteral432 (s::tail)) (s.J-1) l:=by
    rw [hJ]
    have hh:∀A B:ℕ,∀h:A=B,∀x:HistAlias B,
      actualHistAliasWeight432 A (s.J-1) (cast (congrArg HistAlias h.symm) x)=
        actualHistAliasWeight432 B (s.J-1) x:=by
      intro A B h x;subst B;rfl
    exact hh _ _ hW l
  have h:=actualOldOrdinarySpinRosterBoxUpper432 r hw ho hm p a η hη hx hy
  rw [hv,he,hwgt,hJ] at h
  exact h
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinRosterBoxUpper432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinarySpinFilterUniform432
