import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Exact actual chosen finite physical affine row normal
equation and classical fourth-order completion. Here R is the
literal complete protected row carrier, I the active physical
tree-coordinate/color carrier. No probabilistic replacement:
actual numerical inverse action on the same row Gram is
expressed by its normal equation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {I R:Type*}[Fintype I][Fintype R]

def rawTopRowLinear432(L:R→I→ℝ)(a:I→ℝ)(r:R):ℝ:=∑i,L r i*a i
def rawTopRowAffineEnergy432(L:R→I→ℝ)(f:R→ℝ)(a:I→ℝ):ℝ:=
  (1/2)*∑r,(rawTopRowLinear432 L a r+f r)^2

theorem rawTopRowLinearAdd432(L:R→I→ℝ)(a d:I→ℝ)(r:R):
    rawTopRowLinear432 L (fun i=>a i+d i) r=
      rawTopRowLinear432 L a r+rawTopRowLinear432 L d r:=by
  simp [rawTopRowLinear432,mul_add,Finset.sum_add_distrib]

theorem rawTopRowCross432(L:R→I→ℝ)(a:I→ℝ)(q:R→ℝ):
    (∑r,rawTopRowLinear432 L a r*q r)=
      ∑i,a i*(∑r,L r i*q r):=by
  simp_rw [rawTopRowLinear432,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro r hr
  ring

theorem rawTopActualAffineNormalEnergy432(L:R→I→ℝ)(f:R→ℝ)(a0 δ:I→ℝ)
    (hNormal:∀i,∑r,L r i*(rawTopRowLinear432 L a0 r+f r)=0):
    rawTopRowAffineEnergy432 L f (fun i=>a0 i+δ i)=
      rawTopRowAffineEnergy432 L f a0+
      (1/2)*∑r,(rawTopRowLinear432 L δ r)^2:=by
  unfold rawTopRowAffineEnergy432
  simp_rw [rawTopRowLinearAdd432]
  have hCross:(∑r,rawTopRowLinear432 L δ r*(rawTopRowLinear432 L a0 r+f r))=0:=by
    rw [rawTopRowCross432]
    simp [hNormal]
  have hExpand:(∑r,(rawTopRowLinear432 L a0 r+
      rawTopRowLinear432 L δ r+f r)^2)=
      (∑r,(rawTopRowLinear432 L a0 r+f r)^2)+
      (∑r,(rawTopRowLinear432 L δ r)^2)+
      2*(∑r,rawTopRowLinear432 L δ r*(rawTopRowLinear432 L a0 r+f r)):=by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hExpand,hCross]
  ring

/-- Actual stationary inverse action u=F^-1 b, F=L^†L.
Only the same row normal solve hSolve is used. -/
theorem rawTopActualStationaryCompleteSquare432(L:R→I→ℝ)(b u δ:I→ℝ)
    (hSolve:∀i,∑r,L r i*rawTopRowLinear432 L u r=b i):
    (1/2)*(∑r,(rawTopRowLinear432 L δ r)^2)+(∑i,b i*δ i)=
      -(1/2)*(∑i,b i*u i)+
      (1/2)*(∑r,(rawTopRowLinear432 L (fun i=>δ i+u i) r)^2):=by
  have hDu:(∑r,rawTopRowLinear432 L δ r*rawTopRowLinear432 L u r)=∑i,b i*δ i:=by
    rw [rawTopRowCross432]
    simp_rw [hSolve,mul_comm]
  have hU:(∑r,(rawTopRowLinear432 L u r)^2)=∑i,b i*u i:=by
    simp_rw [pow_two]
    rw [rawTopRowCross432]
    simp_rw [hSolve,mul_comm]
  have hExpand:(∑r,(rawTopRowLinear432 L (fun i=>δ i+u i) r)^2)=
      (∑r,(rawTopRowLinear432 L δ r)^2)+
      (∑r,(rawTopRowLinear432 L u r)^2)+
      2*(∑r,rawTopRowLinear432 L δ r*rawTopRowLinear432 L u r):=by
    simp_rw [rawTopRowLinearAdd432]
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  rw [hExpand,hU,hDu]
  ring

/-- True same actual finite stationary classical value.
A supplied exact Taylor remainder is separate from the
quadratic completion (its physical price is order t^5). -/
theorem rawTopActualStationaryQuarticCompletion432
    (L:R→I→ℝ)(f:R→ℝ)(a0 δ b u:I→ℝ)(T0 Tstar rem:ℝ)
    (hNormal:∀i,∑r,L r i*(rawTopRowLinear432 L a0 r+f r)=0)
    (hSolve:∀i,∑r,L r i*rawTopRowLinear432 L u r=b i)
    (hTaylor:Tstar=T0+(∑i,b i*δ i)+rem):
    rawTopRowAffineEnergy432 L f (fun i=>a0 i+δ i)+Tstar=
      rawTopRowAffineEnergy432 L f a0+T0-
        (1/2)*(∑i,b i*u i)+
        (1/2)*(∑r,(rawTopRowLinear432 L (fun i=>δ i+u i) r)^2)+rem:=by
  rw [rawTopActualAffineNormalEnergy432 L f a0 δ hNormal,hTaylor]
  linarith [rawTopActualStationaryCompleteSquare432 L b u δ hSolve]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualAffineNormalEnergy432
#print axioms Step17Source.Occupied.Marked.rawTopActualStationaryCompleteSquare432
#print axioms Step17Source.Occupied.Marked.rawTopActualStationaryQuarticCompletion432
