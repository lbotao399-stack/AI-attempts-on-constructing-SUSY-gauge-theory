import Step05ActualNativeTensorForceKernel432
import Step05ActualNativeCubicExchangePinnedPrice432
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Exact original quartic exchange polynomial from the cubic force
with its true internal joint slot and two independent ordered
external marks. The internal inclusion may be strictly smaller
than the external roster (coarse strike slots are not inverted). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
variable {R I J:Type}[Fintype R][Fintype I][Fintype J][DecidableEq J]

def rawTopNativeRestrictedCubicForceKernel432(T:R→(Fin 3→J)→ℝ)(e:I↪J)(i:I)(a b:J):ℝ:=
  ∑r:R,rawTopNativeCubicPinnedForceTensor432 T r (e i) a b

theorem rawTopNativeRestrictedCubicForceRead432(T:R→(Fin 3→J)→ℝ)(e:I↪J)(v:J→ℝ)(i:I):
    rawTopNativeTensorForce432 T v (e i)=
      ∑a:J,∑b:J,rawTopNativeRestrictedCubicForceKernel432 T e i a b*v a*v b:=by
  rw [rawTopNativeCubicForceKernel432]
  unfold rawTopNativeRestrictedCubicForceKernel432
  simp_rw [Finset.sum_mul]
  calc
    _=∑a:J,∑r:R,∑b:J,rawTopNativeCubicPinnedForceTensor432 T r (e i) a b*v a*v b:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

def rawTopNativeQuarticExchangeRooted432(F:I→J→J→ℝ)(G:Matrix I I ℝ)(i:I)(q:Fin 4→J):ℝ:=
  rawTopNativeCubicExchangeTensor432 F G i (q 0) (q 1) (q 2) (q 3)

theorem rawTopNativeQuarticExchangePolynomial432(F:I→J→J→ℝ)(G:Matrix I I ℝ)(v:J→ℝ):
    let f:=fun i:I=>∑a:J,∑b:J,F i a b*v a*v b
    rawTopNativeTensorPolynomial432 (rawTopNativeQuarticExchangeRooted432 F G) v=dotProduct f (G*ᵥf):=by
  classical
  intro f
  let E:(Fin 4→J)≃(J×J×J×J):={
    toFun q:=(q 0,q 1,q 2,q 3)
    invFun a:=fun i=>if i=0 then a.1 else if i=1 then a.2.1 else if i=2 then a.2.2.1 else a.2.2.2
    left_inv q:=by funext i;fin_cases i <;> simp
    right_inv a:=by rcases a with ⟨a,b,c,d⟩;simp }
  unfold rawTopNativeTensorPolynomial432 rawTopNativeQuarticExchangeRooted432 dotProduct Matrix.mulVec
  apply Finset.sum_congr rfl
  intro i _
  have hE:(∑q:Fin 4→J,rawTopNativeCubicExchangeTensor432 F G i (q 0) (q 1) (q 2) (q 3)*∏t:Fin 4,v (q t))=
      ∑a:J,∑b:J,∑c:J,∑d:J,rawTopNativeCubicExchangeTensor432 F G i a b c d*(v a*v b*v c*v d):=by
    have he:=Fintype.sum_equiv E
      (fun q=>rawTopNativeCubicExchangeTensor432 F G i (q 0) (q 1) (q 2) (q 3)*∏t:Fin 4,v (q t))
      (fun p:J×J×J×J=>rawTopNativeCubicExchangeTensor432 F G i p.1 p.2.1 p.2.2.1 p.2.2.2*(v p.1*v p.2.1*v p.2.2.1*v p.2.2.2))
      (fun q=>by
        change rawTopNativeCubicExchangeTensor432 F G i (q 0) (q 1) (q 2) (q 3)*(∏t:Fin 4,v (q t))=
          rawTopNativeCubicExchangeTensor432 F G i (q 0) (q 1) (q 2) (q 3)*(v (q 0)*v (q 1)*v (q 2)*v (q 3))
        apply congrArg (fun x:ℝ=>rawTopNativeCubicExchangeTensor432 F G i (q 0) (q 1) (q 2) (q 3)*x)
        simp [Fin.prod_univ_succ]
        <;>ring)
    simpa only [Fintype.sum_prod_type] using he
  rw [hE]
  change (∑a:J,∑b:J,∑c:J,∑d:J,rawTopNativeCubicExchangeTensor432 F G i a b c d*(v a*v b*v c*v d))=
    (∑a:J,∑b:J,F i a b*v a*v b)*(∑j:I,G i j*(∑c:J,∑d:J,F j c d*v c*v d))
  unfold rawTopNativeCubicExchangeTensor432
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  let A:=fun a b c d j=>F i a b*G i j*F j c d*(v a*v b*v c*v d)
  calc
    _=∑a:J,∑b:J,∑c:J,∑j:I,∑d:J,A a b c d j:=by
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro b _
      apply Finset.sum_congr rfl;intro c _
      exact Finset.sum_comm
    _=∑a:J,∑b:J,∑j:I,∑c:J,∑d:J,A a b c d j:=by
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro b _
      exact Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro b _
      apply Finset.sum_congr rfl;intro j _
      apply Finset.sum_congr rfl;intro c _
      apply Finset.sum_congr rfl;intro d _
      unfold A
      ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRestrictedCubicForceRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeQuarticExchangePolynomial432
