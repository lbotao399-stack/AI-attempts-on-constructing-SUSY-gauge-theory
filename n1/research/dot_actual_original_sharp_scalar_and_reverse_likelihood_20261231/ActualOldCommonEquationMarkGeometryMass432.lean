import ActualOldFiniteEquationMarkCommonEnvelope432

/-! Actual finite common chart coefficient envelope mass,
not fixed U mass or supremum of already signed coefficients.
Rooted geometric bound independent of chart. Fixed physical
h removed exactly by actual raw word degree weighting.
Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]{k:ℕ}

theorem actualOldGroupedSignCommonGeometryPrice_row432
    (U0:Config n)(x:Site n)(j:ℕ)(r:Fin k):
    (∑mid:Fin (j+1)→Site n,∑y:Site n,
      actualOldGroupedSignCommonGeometryPrice432 x y ⟨(j,r),mid⟩)≤
      (3^4*156:ℝ)*(actualOldGroupedBudget432 k)^j*actualOldGroupedTailBudget432 k:=by
  classical
  let hp:=actualOldHBlockPrice432 (n:=n)
  let tp:=actualOldGroupedTCutPrice432 (n:=n) k
  let rp:=actualOldTailBlockPrice432 (n:=n) r.val
  have hh:∀x y,0≤hp x y:=fun x y=>(norm_nonneg _).trans (actualOldHBlockPrice_bound432 U0 x y)
  have ht:∀x y,0≤tp x y:=fun x y=>(norm_nonneg _).trans (actualOldGroupedTCutPrice_bound432 k U0 x y)
  have hr:∀x y,0≤rp x y:=fun x y=>(norm_nonneg _).trans (actualOldTailBlockPrice_bound432 r.val U0 x y)
  have hTail:∀x,∑y,rp x y≤actualOldGroupedTailBudget432 k:=by
    intro x
    refine (actualOldTailBlockPrice_row432 r.val x).trans ?_
    have hl:(r.val:ℝ)≤k:=by exact_mod_cast r.isLt.le
    unfold actualOldGroupedTailBudget432
    gcongr
  exact actualOldGroupedPositiveChainPrice_row432 hp tp rp hh ht hr
    (3^4*156) (actualOldGroupedBudget432 k) (actualOldGroupedTailBudget432 k)
    (by positivity) (by unfold actualOldGroupedBudget432;positivity)
    (by unfold actualOldGroupedTailBudget432;positivity)
    actualOldHBlockPrice_row432 (actualOldGroupedTCutPrice_row432 k) hTail x j

/-- E1 common chart price (h-weighted singleton), expanded in
the exact actual finite roster coordinates. At fixed selected
(a,b) only 12 true endpoint fibers. -/
theorem actualOldE1CommonGeometryMass432
    (U0:Config n)(h:ℝ)(hh:0<h)(x:Site n)(J:ℕ):
    (∑j∈Finset.range (J+1),∑r:Fin k,
      ∑mid:Fin (j+1)→Site n,∑y:Site n,∑i:OldFermionFiber,
      h*((32/h)*actualOldGroupedSignCommonGeometryPrice432 x y ⟨(j,r),mid⟩))≤
      32*12*(k:ℝ)*(3^4*156)*actualOldGroupedTailBudget432 k*
        (∑j∈Finset.range (J+1),(actualOldGroupedBudget432 k)^j):=by
  classical
  have he:(h*(32/h))=32:=by field_simp [hh.ne']
  simp_rw [←mul_assoc,he,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [←mul_assoc,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _≤∑j∈Finset.range (J+1),∑r:Fin k,
      (3^4*156:ℝ)*(actualOldGroupedBudget432 k)^j*actualOldGroupedTailBudget432 k:=
      Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun r _=>
        actualOldGroupedSignCommonGeometryPrice_row432 U0 x j r
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul,Finset.mul_sum,Finset.sum_mul];ring

/-- Common positive site strike all endpoints/fibers. The
true shape includes twelve output and twelve input fibers,
but no fiber-dependent chart in this deterministic price. -/
theorem actualOldSiteStrikeCommonGeometryAllFiberMass432
    (hk:0<k)(U0:Config n)(x:Site n)(ν:Fin 4)(J:ℕ):
    (∑j∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j+1)→Site n,∑w:Site n,
      ∑i:OldFermionFiber,∑i':OldFermionFiber,
      actualOldSiteStrikeCommonGeometryPrice432 U0 x ν v w ⟨(j,r),mid⟩)≤
      actualOldE2OrdinaryRootFiniteBudget432 k J:=by
  simp_rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [←mul_assoc,←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (actualOldSiteStrikeCommonGeometryPrice_total432 hk U0 x ν J) (by norm_num)

/-- True closed trace diagonal common pre-sum envelope.
Restrict w=v and both identical fibers, multiplicity 12.
No free volume from taking chart sup before sum. -/
theorem actualOldSiteStrikeCommonGeometryTraceMass432
    (hk:0<k)(U0:Config n)(x:Site n)(ν:Fin 4)(J:ℕ):
    (∑j∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j+1)→Site n,∑i:OldFermionFiber,
      actualOldSiteStrikeCommonGeometryPrice432 U0 x ν v v ⟨(j,r),mid⟩)≤
      12*4*(k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j):=by
  classical
  have hOne:∀j:ℕ,∀r:Fin k,∀v:Site n,∀mid:Fin (j+1)→Site n,
      actualOldSiteStrikeCommonGeometryPrice432 U0 x ν v v ⟨(j,r),mid⟩≤
      ∑w:Site n,actualOldSiteStrikeCommonGeometryPrice432 U0 x ν v w ⟨(j,r),mid⟩:=by
    intro j r v mid
    apply Finset.single_le_sum _ (Finset.mem_univ v)
    intro w _
    unfold actualOldSiteStrikeCommonGeometryPrice432
    exact add_nonneg (actualOldRootedRotorPrice_nonneg432 U0 (x,ν) 0 v w ⟨(j,r),mid⟩)
      (Finset.sum_nonneg fun c _=>actualOldRootedRotorPrice_nonneg432 U0
        (retreat x ν,ν) 0 v w ⟨(j,r),mid⟩)
  calc
    _≤∑j∈Finset.range (J+1),∑r:Fin k,∑v:Site n,∑mid:Fin (j+1)→Site n,
      ∑i:OldFermionFiber,∑w:Site n,
      actualOldSiteStrikeCommonGeometryPrice432 U0 x ν v w ⟨(j,r),mid⟩:=
      Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun r _=>
        Finset.sum_le_sum fun v _=>Finset.sum_le_sum fun mid _=>Finset.sum_le_sum fun i _=>
          hOne j r v mid
    _≤_:=by
      simp_rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
        ←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (actualOldSiteStrikeCommonGeometryPrice_total432 hk U0 x ν J) (by norm_num)

end
end XuGap.ActualMicroscopicRowsU01
