import ActualOldGroupedSignFiniteDegreeRebind432
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Countable original OLD grouped polar-sign read. The
actual complete positive path price supplies summability on
the whole dependent index, not only on summed blocks. This
theorem then identifies the true countable read with native
polarity on the actual complete admitted support. The grouped
cap and whole path summability stay named physical receipts. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolarityConvergenceU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

abbrev ActualOldFullGroupedDegreeLabel432 (n k:ℕ):=
  Σ p:ℕ×Fin k,Fin (p.1+1)→Site n

def actualOldFullGroupedDegreeDecode432 {k:ℕ}
    (d:ActualOldFullGroupedDegreeLabel432 n k):ActualOldGroupedSignPath n k:=
  ⟨d.1.1,d.1.2,d.2⟩

def actualOldFullGroupedDegreeEquiv432 (k:ℕ):
    ActualOldFullGroupedDegreeLabel432 n k≃ActualOldGroupedSignPath n k where
  toFun:=actualOldFullGroupedDegreeDecode432
  invFun d:=⟨(d.j,d.r),d.mid⟩
  left_inv d:=by rcases d with ⟨⟨j,r⟩,mid⟩; rfl
  right_inv d:=by cases d; rfl

/-- Actual continuous block restriction after literal H/16
left multiplication on the complete native finite matrix.
No continuity of an unbounded physical operator is used. -/
def actualOldPolaritySiteBlockCLM432
    (U:Config n)(x y:Site n):Op n→L[ℂ] OldColorSpinBlock:=
  LinearMap.toContinuousLinearMap {
    toFun A:=actualOldSiteBlock (((1/16:ℂ) • wilsonH U)*A) x y
    map_add' A B:=by ext i j; simp [actualOldSiteBlock,Matrix.mul_add]
    map_smul' a A:=by ext i j; simp [actualOldSiteBlock,Matrix.mul_smul]
  }

theorem actualOldPolaritySiteBlockCLM_degree432 (U:Config n)(x y:Site n)(m:ℕ):
    actualOldPolaritySiteBlockCLM432 U x y
      ((signCoeff m:ℂ) • (slack (wilsonH U))^m)=
      (((signCoeff m:ℝ):ℂ)/16) •
        actualOldSiteBlock (wilsonH U*(slack (wilsonH U))^m) x y:=by
  ext i j
  simp [actualOldPolaritySiteBlockCLM432,actualOldSiteBlock,smul_mul_assoc,
    mul_smul_comm,smul_smul]
  ring

/-- True countable path roster, all intermediate sites and
grouped residual r, agrees exactly with the admitted
native polarity block. No arbitrary chart clipping of the
native sign is asserted. -/
theorem actualOldFullGroupedPolarityRead432 {k:ℕ}(hk:0<k)
    (U:Config n)(x y:Site n)
    (hSlack:‖slack (wilsonH U)‖≤1023/1024)
    (hBall:∀a b:Site n,
      actualOldBlockHSsq (actualOldSiteBlock ((slack (wilsonH U))^k) a b)≤
        12*(1023/1024:ℝ)^(2*k))
    (hSum:Summable (fun d:ActualOldFullGroupedDegreeLabel432 n k=>
      actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x y
        (actualOldFullGroupedDegreeDecode432 d))):
    (∑' d:ActualOldFullGroupedDegreeLabel432 n k,
      actualOldGroupedSignPathCoeff (actualOldGroupedCutoff k) U x y
        (actualOldFullGroupedDegreeDecode432 d))=
      actualOldSiteBlock (polarity (wilsonH U)) x y:=by
  classical
  rw [hSum.tsum_sigma']
  simp only [tsum_fintype]
  simp_rw [actualOldFullGroupedDegreeDecode432,actualOldGroupedFixedDegree_sum432 U x y _ _ hBall]
  simp_rw [←actualOldPolaritySiteBlockCLM_degree432]
  rw [←(actualOldDegreeBlockEquiv432 k hk).tsum_eq]
  simp only [actualOldDegreeBlockEquiv432,Equiv.coe_fn_mk]
  have hd:∀m:ℕ,m/k*k+m%k=m:=fun m=>by
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div m k
  simp_rw [hd]
  rw [←(actualOldPolaritySiteBlockCLM432 U x y).map_tsum
    (polarity_series_summable (wilsonH U) hSlack)]
  rfl

end
end XuGap.ActualMicroscopicRowsU01
