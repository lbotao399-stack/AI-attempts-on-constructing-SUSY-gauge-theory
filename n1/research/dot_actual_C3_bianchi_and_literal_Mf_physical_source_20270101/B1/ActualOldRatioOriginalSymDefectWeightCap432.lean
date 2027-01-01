import OriginalActualSelectedWindowMean851
import OriginalActualPhysicalWindowDecay851
import Mathlib.Tactic

/-! Exact E of the actual original ordered ratio and the same
window mean, not a new covariance inverse. Source-only. -/
namespace XuGap.ActualSelectedWindowMean851
open Matrix ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
  ActualPhysicalWindowDecay851 ActualPrincipalPathPower851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {G:Type*}[Fintype G][DecidableEq G]

theorem actualOldRatioOriginalSymDefect432
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G):
    A*actualSymCovariance A O-1 =
      (1/2:ℝ) • (actualDefect A O 0 + A*(actualDefect A O 0)ᵀ*A⁻¹) :=by
  have hInv:A*A⁻¹=1:=Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit)
  have hSym:(A⁻¹)ᵀ=A⁻¹:=by
    have hh:=hA.inv.1
    ext i j
    have he:=congrArg (fun X:Matrix G G ℝ=>X i j) hh
    simpa [Matrix.conjTranspose_apply] using he
  calc
    _=A*(actualSymCovariance A O-A⁻¹):=by rw [Matrix.mul_sub,hInv]
    _= _ :=by
      rw [actualSymErrorIdentity A hA O, Matrix.mul_smul, Matrix.mul_add,
        ←Matrix.mul_assoc A A⁻¹, hInv, Matrix.one_mul, Matrix.transpose_mul,
        hSym, Matrix.mul_assoc]

theorem actualOldRatioWeightCapMul432
    (d:G→G→ℝ)(s a b:ℝ)(hs:0≤s)(ha:0≤a)(hb:0≤b)
    (htri:∀i j k,d i j≤d i k+d k j)(F H:Matrix G G ℝ)
    (hF:rowCap (weightAbs d s F) a ∧ colCap (weightAbs d s F) a)
    (hH:rowCap (weightAbs d s H) b ∧ colCap (weightAbs d s H) b):
    rowCap (weightAbs d s (F*H)) (a*b) ∧
      colCap (weightAbs d s (F*H)) (a*b):=by
  let W:=weightAbs d s F*weightAbs d s H
  have hr:=actualAbsRowMul _ _ a b ha hb hF.1 hH.1
  have hc:=actualAbsColMul _ _ a b ha hb hF.2 hH.2
  have he:∀i j,|weightAbs d s (F*H) i j|≤|W i j|:=by
    intro i j
    rw [abs_of_nonneg (weightAbsNonneg _ _ _ _ _)]
    exact (actualWeightedMultiply d s hs htri F H i j).trans (le_abs_self _)
  exact ⟨fun i=>(Finset.sum_le_sum (fun j _=>he i j)).trans (hr i),
    fun j=>(Finset.sum_le_sum (fun i _=>he i j)).trans (hc j)⟩

theorem actualOldRatioWeightCapTranspose432
    (d:G→G→ℝ)(s a:ℝ)(hsym:∀i j,d i j=d j i)(F:Matrix G G ℝ)
    (hF:rowCap (weightAbs d s F) a ∧ colCap (weightAbs d s F) a):
    rowCap (weightAbs d s Fᵀ) a ∧ colCap (weightAbs d s Fᵀ) a:=by
  have he:weightAbs d s Fᵀ=(weightAbs d s F)ᵀ:=by
    ext i j
    simp [weightAbs,hsym i j]
  rw [he]
  exact ⟨hF.2,hF.1⟩

theorem actualOldRatioWeightCapHalfAdd432
    (d:G→G→ℝ)(s a b:ℝ)(F H:Matrix G G ℝ)
    (hF:rowCap (weightAbs d s F) a ∧ colCap (weightAbs d s F) a)
    (hH:rowCap (weightAbs d s H) b ∧ colCap (weightAbs d s H) b):
    rowCap (weightAbs d s ((1/2:ℝ)•(F+H))) ((a+b)/2) ∧
      colCap (weightAbs d s ((1/2:ℝ)•(F+H))) ((a+b)/2):=by
  have he:∀i j,|weightAbs d s ((1/2:ℝ)•(F+H)) i j|≤
    (|weightAbs d s F i j|+|weightAbs d s H i j|)/2:=by
    intro i j
    rw [abs_of_nonneg (weightAbsNonneg _ _ _ _ _),
      abs_of_nonneg (weightAbsNonneg _ _ _ _ _),
      abs_of_nonneg (weightAbsNonneg _ _ _ _ _)]
    simp only [weightAbs, Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,abs_mul,
      abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_right (abs_add_le (F i j) (H i j))
        (Real.exp_nonneg (s*d i j))]
  constructor
  · intro i
    calc
      _≤∑j:G,(|weightAbs d s F i j|+|weightAbs d s H i j|)/2:=
        Finset.sum_le_sum (fun j _=>he i j)
      _≤_:=by rw [←Finset.sum_div,Finset.sum_add_distrib];linarith [hF.1 i,hH.1 i]
  · intro j
    calc
      _≤∑i:G,(|weightAbs d s F i j|+|weightAbs d s H i j|)/2:=
        Finset.sum_le_sum (fun i _=>he i j)
      _≤_:=by rw [←Finset.sum_div,Finset.sum_add_distrib];linarith [hF.2 j,hH.2 j]

theorem actualOldRatioOriginalSymDefectWeightCap432
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)
    (d:G→G→ℝ)(s a k ε:ℝ)(hs:0≤s)(ha:0≤a)(hk:0≤k)(hε:0≤ε)
    (htri:∀i j k,d i j≤d i k+d k j)(hsym:∀i j,d i j=d j i)
    (hAw:rowCap (weightAbs d s A) a ∧ colCap (weightAbs d s A) a)
    (hIw:rowCap (weightAbs d s A⁻¹) k ∧ colCap (weightAbs d s A⁻¹) k)
    (hDw:rowCap (weightAbs d s (actualDefect A O 0)) ε ∧
      colCap (weightAbs d s (actualDefect A O 0)) ε):
    rowCap (weightAbs d s (A*actualSymCovariance A O-1)) ((ε+a*ε*k)/2) ∧
      colCap (weightAbs d s (A*actualSymCovariance A O-1)) ((ε+a*ε*k)/2):=by
  let D:=actualDefect A O 0
  have hDt:=actualOldRatioWeightCapTranspose432 d s ε hsym D hDw
  have hAD:=actualOldRatioWeightCapMul432 d s a ε hs ha hε htri A Dᵀ hAw hDt
  have hM:=actualOldRatioWeightCapMul432 d s (a*ε) k hs (mul_nonneg ha hε) hk htri
    (A*Dᵀ) A⁻¹ hAD hIw
  rw [actualOldRatioOriginalSymDefect432 A hA O]
  exact actualOldRatioWeightCapHalfAdd432 d s ε (a*ε*k) D (A*Dᵀ*A⁻¹) hDw hM

end
end XuGap.ActualSelectedWindowMean851
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioOriginalSymDefect432
#print axioms XuGap.ActualSelectedWindowMean851.actualOldRatioOriginalSymDefectWeightCap432
