import ActualOldE1GroupedFiniteRawMass432
import ActualOldE2OrdinaryGroupedFiniteRawMass432

/-! Common positive geometric physical path envelope for the
literal equation mark BEFORE any selected numerical chart. The
actual rooted derivative prices use only geometry/fixed k,
not U or color. Thus sum of the same per-label sup envelope
is paid by rooted positive bounds, not sup of signed row sum.
Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]{k:ℕ}

theorem actualOldRootedRotorPriceGeometry432
    (U V:Config n)(e:Link n)(a b:Fin 3)(x y:Site n)
    (d:ActualOldFullGroupedDegreeLabel432 n k):
    actualOldRootedRotorPrice432 U e a x y d=actualOldRootedRotorPrice432 V e b x y d:=by
  rfl

/-- True same positive geometric envelope for one physical
symmetric site strike. Held Ad entries and the physical
half generator have norm≤1. No chart-dependent probability
or independent strike row. -/
def actualOldSiteStrikeCommonGeometryPrice432
    (U0:Config n)(x:Site n)(ν:Fin 4)
    (v w:Site n)(d:ActualOldFullGroupedDegreeLabel432 n k):ℝ:=
  actualOldRootedRotorPrice432 U0 (x,ν) 0 v w d+
    ∑c:Fin 3,actualOldRootedRotorPrice432 U0 (retreat x ν,ν) 0 v w d

theorem actualOldSiteStrikeCommonGeometryPrice_bound432
    (U U0:Config n)(x:Site n)(ν:Fin 4)(a:Fin 3)
    (v w:Site n)(i j:OldFermionFiber)(d:ActualOldFullGroupedDegreeLabel432 n k):
    ‖actualOldTrueGroupedDPathSiteStrike U x ν a v w
      (actualOldFullGroupedDegreeDecode432 d) i j‖≤
      actualOldSiteStrikeCommonGeometryPrice432 U0 x ν v w d:=by
  unfold actualOldTrueGroupedDPathSiteStrike actualOldGroupedDPathSiteStrike
    actualOldSiteStrikeCommonGeometryPrice432
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [←actualOldRootedRotorPriceGeometry432 U U0 (x,ν) a 0]
    exact actualOldRootedRotorDStrikeBound432 U (x,ν) a v w i j d
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _=>?_)
    rw [norm_mul,←actualOldRootedRotorPriceGeometry432 U U0 (retreat x ν,ν) c 0]
    exact (mul_le_of_le_one_left (norm_nonneg _) (actualOldAdjColorEntryBound432
      (U (retreat x ν,ν))⁻¹ a c)).trans
      (actualOldRootedRotorDStrikeBound432 U (retreat x ν,ν) c v w i j d)

/-- Full grouped sign path common positive geometry price.
Actual H/Tcut/R support and magnitude from true original
whole block, no numerical U retained. -/
def actualOldGroupedSignCommonGeometryPrice432
    (v w:Site n)(d:ActualOldFullGroupedDegreeLabel432 n k):ℝ:=
  actualOldGroupedPositiveChainPrice432
    actualOldHBlockPrice432 (actualOldGroupedTCutPrice432 k)
    (actualOldTailBlockPrice432 d.1.2.val) v w d.1.1 d.2

theorem actualOldGroupedSignCommonGeometryPrice_bound432
    (U:Config n)(v w:Site n)(d:ActualOldFullGroupedDegreeLabel432 n k):
    ‖actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U v w
        (actualOldFullGroupedDegreeDecode432 d)‖≤
      actualOldGroupedSignCommonGeometryPrice432 v w d:=
  actualOldGroupedSignPathCoeff_price432 U v w
    (actualOldFullGroupedDegreeDecode432 d)
    actualOldHBlockPrice432 (actualOldGroupedTCutPrice432 k)
    (actualOldTailBlockPrice432 d.1.2.val)
    (actualOldHBlockPrice_bound432 U)
    (actualOldGroupedTCutPrice_bound432 k U)
    (actualOldTailBlockPrice_bound432 d.1.2.val U)

/-- Complete common derivative geometry envelope summed on
true endpoints and all path positions, without a numerical
sup after choosing a chart per path. -/
theorem actualOldSiteStrikeCommonGeometryPrice_total432
    (hk:0<k)(U0:Config n)(x:Site n)(ν:Fin 4)(J:ℕ):
    (∑j∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j+1)→Site n,∑w:Site n,
      actualOldSiteStrikeCommonGeometryPrice432 U0 x ν v w ⟨(j,r),mid⟩)≤
      4*(k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j):=by
  classical
  let C:ℝ:=(k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j)
  unfold actualOldSiteStrikeCommonGeometryPrice432
  calc
    _≤C+∑c:Fin 3,C:=by
      simp_rw [Finset.sum_add_distrib]
      refine add_le_add (actualOldRootedRotorCompleteFiniteTotal432 hk U0 (x,ν) 0 J) ?_
      calc
        _=∑c:Fin 3,∑j∈Finset.range (J+1),∑r:Fin k,
          ∑v:Site n,∑mid:Fin (j+1)→Site n,∑w:Site n,
          actualOldRootedRotorPrice432 U0 (retreat x ν,ν) 0 v w ⟨(j,r),mid⟩:=by
            simp only [Finset.sum_comm]
        _≤_:=Finset.sum_le_sum fun c _=>actualOldRootedRotorCompleteFiniteTotal432 hk U0 (retreat x ν,ν) 0 J
    _=_:=by simp [C,Finset.sum_const,nsmul_eq_mul];ring

end
end XuGap.ActualMicroscopicRowsU01
