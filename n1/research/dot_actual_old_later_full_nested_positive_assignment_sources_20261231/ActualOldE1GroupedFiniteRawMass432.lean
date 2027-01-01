import ActualOldE1LiteralCloverEntryPrice432

/-! Actual protection E1 finite full singleton mass before
Wick/physical scalar, positive genuine fixed-source grouped
path sum. No independent curvature entry bound, no physical
volume. True caller supplies complete local leaf chords on
the original protected chart. Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]{k:ℕ}

theorem actualOldGroupedDEntryPrice432(U:Config n)(x y:Site n)
    (d:ActualOldFullGroupedDegreeLabel432 n k)(i j:OldFermionFiber):
    ‖actualOldTrueGroupedDPathCoeff U x y (actualOldFullGroupedDegreeDecode432 d) i j‖≤
      ‖actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x y
        (actualOldFullGroupedDegreeDecode432 d)‖:=by
  unfold actualOldTrueGroupedDPathCoeff actualOldGroupedDPathCoeff
  rw [norm_mul,norm_mul,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  have hGrade:‖gradingSpin i.1 i.1‖=1:=by
    fin_cases i.1 <;> norm_num [gradingSpin]
  rw [hGrade,mul_one]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
    (actualOldFiniteMatrixEntryNorm432 _ i j)

theorem actualOldE1GroupedRawWeightedPoint432
    (β h t:ℝ)(hh:0<h)(ht:0<t)
    (U:Config n)(x:Site n)(α:Fin 2)(a:Fin 3)(b:Fin 2)
    (i:Slot n)(d:ActualOldFullGroupedDegreeLabel432 n k)
    (hLeaf:∀ρ σ p:Fin 4,‖holonomy U x (cloverLeaves ρ σ p)-1‖≤t):
    h*‖actualOldEquationPathCoeff β h t U x α
      (.e1 a b i (actualOldFullGroupedDegreeDecode432 d))‖≤
      32*‖actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x i.1
        (actualOldFullGroupedDegreeDecode432 d)‖:=by
  unfold actualOldEquationPathCoeff
  split
  · simp only [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hh ht)]
    calc
      _≤h*(2/(h*t)*(16*t)*
        ‖actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x i.1
          (actualOldFullGroupedDegreeDecode432 d)‖):=by
        gcongr
        · exact actualOldCurvatureSpinEntryBound432 U x a t ht.le hLeaf _ _
        · exact actualOldGroupedDEntryPrice432 U x i.1 d (originalPlusIndex b,a) i.2
      _=_:=by field_simp [hh.ne',ht.ne'] <;> ring
  · simp
    positivity

theorem actualOldGroupedSignPathFixedSourceRow432
    (U:Config n)(x:Site n)(j:ℕ)(r:Fin k):
    (∑mid:Fin (j+1)→Site n,∑y:Site n,
      ‖actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x y
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩)‖)≤
      (3^4*156:ℝ)*(actualOldGroupedBudget432 k)^j*actualOldGroupedTailBudget432 k:=by
  classical
  let hp:=actualOldHBlockPrice432 (n:=n)
  let tp:=actualOldGroupedTCutPrice432 (n:=n) k
  let rp:=actualOldTailBlockPrice432 (n:=n) r.val
  have hh:∀x y,0≤hp x y:=fun x y=>(norm_nonneg _).trans (actualOldHBlockPrice_bound432 U x y)
  have ht:∀x y,0≤tp x y:=fun x y=>(norm_nonneg _).trans (actualOldGroupedTCutPrice_bound432 k U x y)
  have hr:∀x y,0≤rp x y:=fun x y=>(norm_nonneg _).trans (actualOldTailBlockPrice_bound432 r.val U x y)
  have hTail:∀x,∑y,rp x y≤actualOldGroupedTailBudget432 k:=by
    intro x
    refine (actualOldTailBlockPrice_row432 r.val x).trans ?_
    have hl:(r.val:ℝ)≤k:=by exact_mod_cast r.isLt.le
    unfold actualOldGroupedTailBudget432
    gcongr
  calc
    _≤∑mid:Fin (j+1)→Site n,∑y:Site n,
      actualOldGroupedPositiveChainPrice432 hp tp rp x y j mid:=
      Finset.sum_le_sum fun mid _=>Finset.sum_le_sum fun y _=>
        actualOldGroupedSignPathCoeff_price432 U x y ⟨j,r,mid⟩ hp tp rp
          (actualOldHBlockPrice_bound432 U) (actualOldGroupedTCutPrice_bound432 k U)
          (actualOldTailBlockPrice_bound432 r.val U)
    _≤_:=actualOldGroupedPositiveChainPrice_row432 hp tp rp hh ht hr
      (3^4*156) (actualOldGroupedBudget432 k) (actualOldGroupedTailBudget432 k)
      (by positivity) (by unfold actualOldGroupedBudget432;positivity)
      (by unfold actualOldGroupedTailBudget432;positivity)
      actualOldHBlockPrice_row432 (actualOldGroupedTCutPrice_row432 k) hTail x j

/-- Actual E1 fixed (a,b) and whole true singleton mark
path roster through finite grouped count J. Final sum over the
six genuine outer a,b choices remains a fixed finite count. -/
theorem actualOldE1GroupedFiniteRawMass432
    (β h t:ℝ)(hh:0<h)(ht:0<t)
    (U:Config n)(x:Site n)(α:Fin 2)(a:Fin 3)(b:Fin 2)(J:ℕ)
    (hLeaf:∀ρ σ p:Fin 4,‖holonomy U x (cloverLeaves ρ σ p)-1‖≤t):
    (∑j∈Finset.range (J+1),∑r:Fin k,
      ∑mid:Fin (j+1)→Site n,∑w:Site n,∑i:OldFermionFiber,
      h*‖actualOldEquationPathCoeff β h t U x α
        (.e1 a b (w,i) (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩))‖)≤
      32*12*(k:ℝ)*(3^4*156)*actualOldGroupedTailBudget432 k*
      (∑j∈Finset.range (J+1),(actualOldGroupedBudget432 k)^j):=by
  classical
  calc
    _≤∑j∈Finset.range (J+1),∑r:Fin k,
      ∑mid:Fin (j+1)→Site n,∑w:Site n,∑i:OldFermionFiber,
      32*‖actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩)‖:=
      Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun r _=>
        Finset.sum_le_sum fun mid _=>Finset.sum_le_sum fun w _=>Finset.sum_le_sum fun i _=>
          actualOldE1GroupedRawWeightedPoint432 β h t hh ht U x α a b (w,i) ⟨(j,r),mid⟩ hLeaf
    _≤_:=by
      simp_rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      simp_rw [←mul_assoc,←Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _≤∑j∈Finset.range (J+1),∑r:Fin k,
            (3^4*156:ℝ)*(actualOldGroupedBudget432 k)^j*actualOldGroupedTailBudget432 k:=
          Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun r _=>
            actualOldGroupedSignPathFixedSourceRow432 U x j r
        _=_:=by simp [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,Finset.sum_mul];ring

end
end XuGap.ActualMicroscopicRowsU01
