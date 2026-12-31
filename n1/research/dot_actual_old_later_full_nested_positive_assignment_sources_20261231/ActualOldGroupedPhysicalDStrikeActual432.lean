import ActualOldGroupedRotorRadialDerivative432

/-! Actual original complete physical one-link Ddot client.
All derivative price and smoothness sources are now the
literal original finite block rotor, actual cutoff and
geometric full assigned path bank. On nonzero original
gauge density, actual native Ddot is recovered on same
open rotor, no independent local or full-path derivative
receipt. Source only; no Lean replay. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

/-- The fixed k actual derivative constant is chosen once,
independent of physical U, period, link or color. -/
def actualOldGroupedCutoffM432(k:ℕ):ℝ:=
  Classical.choose (actualOldGroupedCutoff_derivativeBound432 k)

theorem actualOldGroupedCutoffM_spec432(k:ℕ):
    0≤actualOldGroupedCutoffM432 k∧
      ∀s:ℝ,|deriv (actualOldGroupedCutoff k) s|≤actualOldGroupedCutoffM432 k:=
  Classical.choose_spec (actualOldGroupedCutoff_derivativeBound432 k)

def actualOldGroupedRotorLocalPriceActual432(k:ℕ)(U:Config n)(e:Link n)(c:Fin 3):
    ActualOldGroupedRotorLocalDerivativePrice432 k U e c:=
  actualOldGroupedRotorLocalPriceFromBounds432 k U e c (actualOldGroupedCutoffM432 k)
    (actualOldGroupedCutoffM_spec432 k).1
    (fun x y τ=>((actualOldGroupedRotorH_smooth432 U e c x y).differentiable (by simp)) τ)
    (fun x y τ=>((actualOldGroupedRotorT_smooth432 k U e c x y).differentiable (by simp)) τ)
    (fun r x y τ=>((actualOldGroupedRotorR_smooth432 r.val U e c x y).differentiable (by simp)) τ)
    (actualOldGroupedRotorH_derivBound432 U e c)
    (fun x y τ=>actualOldGroupedRotorT_derivBound432 k U e c x y τ (actualOldGroupedCutoffM432 k)
      (actualOldGroupedCutoffM_spec432 k).1 (actualOldGroupedCutoffM_spec432 k).2)
    (fun r=>actualOldGroupedRotorR_derivBound432 r.val U e c)

/-- Native true original physical left Ddot on nonzero gauge
support, fixed grouped k as original. Whole complete grouped
derivative price is constructed, not a caller hypothesis. -/
theorem actualOldGroupedPhysicalDStrikeRead_actual432
    {k:ℕ}(hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (β:ℝ)(U:Config n)(hU:gaugeDensity β U≠0)(e:Link n)(a:Fin 3)
    (x y:Site n)(i j:OldFermionFiber):
    originalPhysicalStrike (fun V=>overlap V (x,i) (y,j)) e a U=
      ∑' d:ActualOldFullGroupedDegreeLabel432 n k,
        actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U e a x y
          (actualOldFullGroupedDegreeDecode432 d) i j:=by
  unfold originalPhysicalStrike velocity
  exact actualOldGroupedPhysicalDStrikeRead_fromLocal432 U e a
    (actualOldGroupedRotorLocalPriceActual432 k U e a) hk hBudget x y i j
    (actualOldAdmittedRotorNeighborhood_direct432 k β U e a hU)

/-- Complete native actual path derivative Summable on all
real U. The preceding physical D identity separately uses
nonzero original gauge density. -/
theorem actualOldGroupedActualDStrike_summable432
    {k:ℕ}(hk:0<k)(hBudget:actualOldGroupedBudget432 k<1)
    (U:Config n)(e:Link n)(a:Fin 3)(x y:Site n)(i j:OldFermionFiber):
    Summable (fun d:ActualOldFullGroupedDegreeLabel432 n k=>
      actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U e a x y
        (actualOldFullGroupedDegreeDecode432 d) i j):=by
  let P:=actualOldGroupedRotorLocalPriceActual432 k U e a
  have hp:=actualOldGroupedRotorFullDerivativePrice_summable432 U e a P hk hBudget x y
  have hn:Summable (fun d:ActualOldFullGroupedDegreeLabel432 n k=>
      ‖deriv (actualOldGroupedRotorEntry432 U e a x y i j d) 0‖):=
    hp.of_nonneg_of_le (fun d=>norm_nonneg _)
      (fun d=>(actualOldGroupedRotorFullDerivative_bound432 U e a P x y i j d 0).2)
  exact hn.of_norm.mul_left (-1/2:ℂ)

end
end XuGap.ActualMicroscopicRowsU01
