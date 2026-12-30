import OriginalActualMixedSelectedHeld432
import OriginalActualSelectedInverseGap432
import OriginalActualInverseOrderConstant432
import Mathlib.Tactic
/-! Actual selected held inverse mixed RC price. Reuse the exact
ordered inverse word bound with zero metric on the finite selected
read set, and the genuine selected covariance floor at zero order.
The resulting cardinality is |I_Gamma|, not the full lattice. -/
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace XuGap.OriginalActualMixedSelectedInverseRC432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 ActualSelectedCovarianceDerived851 ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
 OriginalActualMixedSelectedHeld432 OriginalActualSelectedInverseGap432
 OriginalActualInverseMixedExpBudget432 OriginalActualInverseOrderConstant432
 OriginalActualSelectedWeightedCovariance432 OriginalActualHeldScorePrice432
variable {M:Type*}{I G R:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype R]

theorem actual_selected_held_inverse_mixed_rc
    (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(l:List M)(hl:l≠[])
    (m K t:ℝ)(hm:0<m)(hK:0≤K)(ht:0≤t)(ht1:t≤1)
    (hfloor:(selectedCovMixed w F O []-m•(1:Matrix I I ℝ)).PosSemidef)
    (hCov:∀p,p≠[]→p.length≤l.length→∀i j,|selectedCovMixed w F O p i j|≤K*t):
    RC (selectedHeldInverseMixed w F O l)
      ((Fintype.card I:ℝ)*(max 0 (fixedOrderConstant m⁻¹ K 1 (Fintype.card I:ℝ) l.length*t))):=by
  let C:=selectedCovMixed w F O
  let Q:=(C [])⁻¹
  have hpos: (C []).PosDef:=actualPositiveFromFloor _ m hm hfloor
  have hq:=inverse_cap_from_floor (C []) m hm hfloor
  have hnorm:=actualPositiveMatrixNorm Q m⁻¹ (inv_nonneg.mpr hm.le) hpos.inv.posSemidef hq
  have hQ (i j:I):|Q i j|≤m⁻¹:=(actualOpEntry Q i j).trans hnorm
  have hcard:0≤(Fintype.card I:ℝ):=Nat.cast_nonneg _
  apply actual_selected_inverse_entry_rc _ _ (le_max_left _ _)
  intro i j
  have h:=actual_full_mixed_inverse_exponential C Q
    (fun _ _=>0) (fun _=>1) 0 m⁻¹ K t 1 (Fintype.card I:ℝ) 0 l hl
    (by norm_num) (inv_nonneg.mpr hm.le) hK ht ht1 (by norm_num) hcard (by norm_num)
    (by intro x;norm_num) (by intro x y;norm_num) (by intro x;norm_num)
    (by intro x y;norm_num [Real.exp_zero]) (by intro x y z;norm_num)
    (fun p hp hlen i j=>by simpa using hCov p hp hlen i j)
    (fun i j=>by simpa using hQ i j) (by intro x; simp) i j
  rw [actual_inverse_constant_order_only] at h
  apply le_max_of_le_right _
  simpa [selectedHeldInverseMixed,C,Q] using h

end XuGap.OriginalActualMixedSelectedInverseRC432
#print axioms XuGap.OriginalActualMixedSelectedInverseRC432.actual_selected_held_inverse_mixed_rc
