import Step05ActualNativeRootPinMatrixTransport432
import Step05ActualNativeRestrictedCubicForcePrice432

/-! Genuine complete ordered cubic-force tensor and quartic exchange:
the inverse transports the right cubic root, and same-root numbered
concatenation is precisely the literal original exchange coefficient.
No assumption of symmetry of the numbered external slots. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
variable {I J X:Type}[Fintype I][Fintype J][DecidableEq J][PseudoMetricSpace X]

theorem rawTopNativeCubicForceRootPin432(i0:I→X)(j0:J→X)(ρ:ℝ)
    (F:I→J→J→ℝ)(B:ℝ)(hB:0≤B)
    (hF:∀i:I,∑a:J,∑b:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F i a b≤B)
    (hPin:∀a:J,∀left:Bool,(∑i:I,∑b:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F i
      (if left then a else b) (if left then b else a))≤B):
    rawTopNativeRootPinBound432 i0 j0 ρ (fun i (q:Fin 2→J)=>F i (q 0) (q 1)) B:=by
  let E:(Fin 2→J)≃(J×J):={
    toFun q:=(q 0,q 1)
    invFun p:=fun s=>if s=0 then p.1 else p.2
    left_inv q:=by funext s;fin_cases s <;> simp
    right_inv p:=by rcases p with ⟨a,b⟩;simp }
  let W:=rawTopNativeTensorRootWeight432 i0 j0 ρ (fun i (q:Fin 2→J)=>F i (q 0) (q 1))
  have he(i:I)(q:Fin 2→J):W i q=rawTopNativeCubicForceWeight432 i0 j0 ρ F i (q 0) (q 1):=by
    unfold W rawTopNativeTensorRootWeight432 rawTopNativeCubicForceWeight432
    rw [Fin.prod_univ_two]
    ring
  refine ⟨hB,?_,?_⟩
  · intro i
    change (∑q:Fin 2→J,W i q)≤B
    rw [Fintype.sum_equiv E _ (fun p=>rawTopNativeCubicForceWeight432 i0 j0 ρ F i p.1 p.2) (he i), Fintype.sum_prod_type]
    exact hF i
  · intro s a
    unfold rawTopNativePinnedTensorMass432
    change (∑i:I,∑q:Fin 2→J,if q s=a then W i q else 0)≤B
    have hs:s=0∨s=1:=by omega
    rcases hs with rfl|rfl
    · have h(i:I):(∑q:Fin 2→J,if q 0=a then W i q else 0)=∑b:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F i a b:=by
        rw [Fintype.sum_equiv E _ (fun p=>if p.1=a then rawTopNativeCubicForceWeight432 i0 j0 ρ F i p.1 p.2 else 0) (fun q=>by rw [he];rfl),Fintype.sum_prod_type,Finset.sum_comm]
        simp
      simp_rw [h]
      simpa using hPin a true
    · have h(i:I):(∑q:Fin 2→J,if q 1=a then W i q else 0)=∑b:J,rawTopNativeCubicForceWeight432 i0 j0 ρ F i b a:=by
        rw [Fintype.sum_equiv E _ (fun p=>if p.2=a then rawTopNativeCubicForceWeight432 i0 j0 ρ F i p.1 p.2 else 0) (fun q=>by rw [he];rfl),Fintype.sum_prod_type]
        simp
      simp_rw [h]
      simpa using hPin a false

theorem rawTopNativeQuarticExchangeRootPin432(i0:I→X)(j0:J→X)(ρ:ℝ)(hρ:0≤ρ)
    (F:I→J→J→ℝ)(G:Matrix I I ℝ)(B C:ℝ)
    (hF:rawTopNativeRootPinBound432 i0 j0 ρ (fun i (q:Fin 2→J)=>F i (q 0) (q 1)) B)
    (hG:rawTopNativeRectCap432 i0 i0 (2*ρ) G C):
    rawTopNativeRootPinBound432 i0 j0 ρ (rawTopNativeQuarticExchangeRooted432 F G) (B*(B*C)):=by
  let f:=fun i (q:Fin 2→J)=>F i (q 0) (q 1)
  have h:=rawTopNativeRootPinMatrixTransport432 i0 i0 j0 ρ hρ f G B C hF (by simpa using hG)
  have he:rawTopNativeTensorConcat432 f (rawTopNativeRootMatrixTransport432 f G)=rawTopNativeQuarticExchangeRooted432 F G:=by
    funext i q
    unfold rawTopNativeTensorConcat432 rawTopNativeRootMatrixTransport432 rawTopNativeQuarticExchangeRooted432 rawTopNativeCubicExchangeTensor432 f
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change F i (q 0) (q 1)*(G i j*F j (q 2) (q 3))=_
    ring
  rw [←he]
  exact rawTopNativeRootPinConcat432 i0 j0 ρ f (rawTopNativeRootMatrixTransport432 f G) B (B*C) hF h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicForceRootPin432
#print axioms Step17Source.Occupied.Marked.rawTopNativeQuarticExchangeRootPin432
