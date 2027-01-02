import Step05ActualNativeCubicExchangePolynomial432
import Step05ActualNativeCubicForceExternalPin432
import Step05ActualNativeFiniteWindowSum432

/-! The original cubic force contraction sums the physical roots
once and restricts only the internal inversion slot. Both external
ordered marks remain all-strike labels. Root and either pin use
the identical actual numbered cubic tensor estimate with fourfold
weight reserve. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
variable {X R I J:Type}[PseudoMetricSpace X][Fintype R][Fintype I][Fintype J][DecidableEq J]

theorem rawTopNativeRestrictedCubicForcePrice432(r0:R→X)(j0:J→X)(ρ:ℝ)(hρ:0≤ρ)
    (T:R→(Fin 3→J)→ℝ)(e:I↪J)(B:ℝ)
    (hPin:∀s:Fin 3,∀j:J,rawTopNativePinnedTensorMass432 r0 j0 (4*ρ) T s j≤B):
    let F:=rawTopNativeRestrictedCubicForceKernel432 T e
    let i0:=j0∘e
    (∀i:I,∑a:J,∑b:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F i a b≤3*B)∧
    (∀a:J,∀left:Bool, (∑i:I,∑b:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F i
      (if left then a else b) (if left then b else a))≤3*B):=by
  classical
  intro F i0
  let w:=fun r (j a b:J)=>|rawTopNativeCubicPinnedForceTensor432 T r j a b| *
      (Real.exp (ρ*dist (j0 j) (j0 a))*Real.exp (ρ*dist (j0 j) (j0 b)))
  have hW(r:R)(i a b:J):0≤w r i a b:=by unfold w;positivity
  have hPoint(i:I)(a b:J):rawTopNativeCubicForceWeight432 i0 j0 ρ F i a b≤∑r:R,w r (e i) a b:=by
    unfold rawTopNativeCubicForceWeight432 F rawTopNativeRestrictedCubicForceKernel432 i0 w
    rw [mul_assoc,←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) (by positivity)
  constructor
  · intro i
    calc
      _≤∑a:J,∑b:J,∑r:R,w r (e i) a b:=Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun b _=>hPoint i a b))
      _=∑a:J,∑r:R,∑b:J,w r (e i) a b:=Finset.sum_congr rfl (fun a _=>Finset.sum_comm)
      _=∑r:R,∑a:J,∑b:J,w r (e i) a b:=Finset.sum_comm
      _≤_:=rawTopNativeCubicForceInnerPinnedPrice432 r0 j0 ρ hρ T B hPin (e i)
  · intro a left
    let c:=fun (j:J)=>∑b:J,∑r:R,w r j (if left then a else b) (if left then b else a)
    calc
      _≤∑i:I,c (e i):=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun b _=>hPoint i _ _))
      _≤∑j:J,c j:=rawTopNativeFiniteWindowSubsum432 e c (fun j=>Finset.sum_nonneg (fun b _=>Finset.sum_nonneg (fun r _=>hW r _ _ _)))
      _=∑j:J,∑r:R,∑b:J,w r j (if left then a else b) (if left then b else a):=by
        unfold c
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _=∑r:R,∑j:J,∑b:J,w r j (if left then a else b) (if left then b else a):=Finset.sum_comm
      _≤_:=rawTopNativeCubicForceExternalPinnedPrice432 r0 j0 ρ hρ T B hPin a left
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRestrictedCubicForcePrice432
