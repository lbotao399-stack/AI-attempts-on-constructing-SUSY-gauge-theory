import Step05ActualRawTopPhysicalCovFaceFirst432
import Mathlib.Tactic
import Mathlib.Algebra.Group.Fin.Basic

/-! Exact native periodic discrete Hodge decomposition at degree one.
For a curl-free cochain average the path primitive over every
translated endpoint, not an arbitrarily cut nonperiodic primitive.
The residual constant is the actual uniform torus mean. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators Fin.NatCast
noncomputable section
variable {n:ℕ}[NeZero n]

def rawTopNativeSiteAdd432(x d:Site n):Site n:=
  (x.1+d.1,x.2.1+d.2.1,x.2.2.1+d.2.2.1,x.2.2.2+d.2.2.2)

def rawTopNativeSiteTranslateEquiv432(x:Site n):Site n≃Site n where
  toFun d:=rawTopNativeSiteAdd432 x d
  invFun d:=(d.1-x.1,d.2.1-x.2.1,d.2.2.1-x.2.2.1,d.2.2.2-x.2.2.2)
  left_inv d:=by rcases x with ⟨x0,x1,x2,x3⟩; rcases d with ⟨d0,d1,d2,d3⟩; simp [rawTopNativeSiteAdd432]
  right_inv d:=by rcases x with ⟨x0,x1,x2,x3⟩; rcases d with ⟨d0,d1,d2,d3⟩; simp [rawTopNativeSiteAdd432]

def rawTopNativeDisplacementPath432(d:Site n):List (Fin 4):=
  List.replicate d.1.val 0++List.replicate d.2.1.val 1++
  List.replicate d.2.2.1.val 2++List.replicate d.2.2.2.val 3

theorem rawTopNativeReplicatePathEnd432(x:Site n)(i:Fin 4)(k:ℕ):
    coord (pathEnd x (List.replicate k i)) 0=coord x 0+(if i=0 then (k:Fin n) else 0) ∧
    coord (pathEnd x (List.replicate k i)) 1=coord x 1+(if i=1 then (k:Fin n) else 0) ∧
    coord (pathEnd x (List.replicate k i)) 2=coord x 2+(if i=2 then (k:Fin n) else 0) ∧
    coord (pathEnd x (List.replicate k i)) 3=coord x 3+(if i=3 then (k:Fin n) else 0):=by
  induction k generalizing x with
  | zero => simp [pathEnd]
  | succ k ih =>
    simp only [List.replicate_succ,pathEnd]
    obtain ⟨h0,h1,h2,h3⟩:=ih (advance x i)
    fin_cases i <;> simp [coord,advance,Nat.cast_succ,add_assoc,add_comm,add_left_comm] at h0 h1 h2 h3 ⊢ <;>
      aesop

theorem rawTopNativeDisplacementEnd432(x d:Site n):
    pathEnd x (rawTopNativeDisplacementPath432 d)=rawTopNativeSiteAdd432 x d:=by
  unfold rawTopNativeDisplacementPath432
  simp only [pathEnd_append]
  let x0:=pathEnd x (List.replicate d.1.val 0)
  let x1:=pathEnd x0 (List.replicate d.2.1.val 1)
  let x2:=pathEnd x1 (List.replicate d.2.2.1.val 2)
  let x3:=pathEnd x2 (List.replicate d.2.2.2.val 3)
  change x3=_
  obtain ⟨a0,a1,a2,a3⟩:=rawTopNativeReplicatePathEnd432 x 0 d.1.val
  obtain ⟨b0,b1,b2,b3⟩:=rawTopNativeReplicatePathEnd432 x0 1 d.2.1.val
  obtain ⟨c0,c1,c2,c3⟩:=rawTopNativeReplicatePathEnd432 x1 2 d.2.2.1.val
  obtain ⟨d0,d1,d2,d3⟩:=rawTopNativeReplicatePathEnd432 x2 3 d.2.2.2.val
  change coord x0 0=_ at a0
  change coord x0 1=_ at a1
  change coord x0 2=_ at a2
  change coord x0 3=_ at a3
  change coord x1 0=_ at b0
  change coord x1 1=_ at b1
  change coord x1 2=_ at b2
  change coord x1 3=_ at b3
  change coord x2 0=_ at c0
  change coord x2 1=_ at c1
  change coord x2 2=_ at c2
  change coord x2 3=_ at c3
  change coord x3 0=_ at d0
  change coord x3 1=_ at d1
  change coord x3 2=_ at d2
  change coord x3 3=_ at d3
  simp only [if_true,if_false,Fin.reduceEq,add_zero,Fin.natCast_eq_mk (d.1.isLt),Fin.natCast_eq_mk (d.2.1.isLt),
    Fin.natCast_eq_mk (d.2.2.1.isLt),Fin.natCast_eq_mk (d.2.2.2.isLt),Fin.eta] at a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3
  rw [c0,b0,a0] at d0
  rw [c1,b1,a1] at d1
  rw [c2,b2,a2] at d2
  rw [c3,b3,a3] at d3
  exact Prod.ext d0 (Prod.ext d1 (Prod.ext d2 d3))

def rawTopNativeCurlPrimitive432(a:Cochain n)(x:Site n):ℝ:=
  (∑d:Site n,pathSum a x (rawTopNativeDisplacementPath432 d))/(Fintype.card (Site n):ℝ)

def rawTopNativeCurlMean432(a:Cochain n)(j:Fin 4):ℝ:=
  (∑x:Site n,a (x,j))/(Fintype.card (Site n):ℝ)

theorem rawTopNativeClosedCochain432(a:Cochain n)(hc:∀x j i,curl a x j i=0)(x:Site n)(j:Fin 4):
    a (x,j)=rawTopNativeCurlPrimitive432 a x-rawTopNativeCurlPrimitive432 a (advance x j)+rawTopNativeCurlMean432 a j:=by
  have hz:∀x (p:List (Fin 4)),pathCurl a x j p=0:=by
    intro x p
    induction p generalizing x with
    | nil=>rfl
    | cons i p ih=>simp [pathCurl,hc,ih]
  have hp:∀d:Site n,a (x,j)+pathSum a (advance x j) (rawTopNativeDisplacementPath432 d)=
      pathSum a x (rawTopNativeDisplacementPath432 d)+a (rawTopNativeSiteAdd432 x d,j):=by
    intro d
    have h:=pathStokes a x j (rawTopNativeDisplacementPath432 d)
    rw [hz,rawTopNativeDisplacementEnd432] at h
    linarith
  have hs:(∑d:Site n,(a (x,j)+pathSum a (advance x j) (rawTopNativeDisplacementPath432 d)))=
      ∑d:Site n,(pathSum a x (rawTopNativeDisplacementPath432 d)+a (rawTopNativeSiteAdd432 x d,j)):=
    Finset.sum_congr rfl (fun d _=>hp d)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hs
  have htrans:∑d:Site n,a (rawTopNativeSiteAdd432 x d,j)=∑d:Site n,a (d,j):=
    Fintype.sum_equiv (rawTopNativeSiteTranslateEquiv432 x) _ _ (fun _=>rfl)
  rw [htrans] at hs
  unfold rawTopNativeCurlPrimitive432 rawTopNativeCurlMean432
  have hn:0<(Fintype.card (Site n):ℝ):=by positivity
  field_simp [hn.ne']
  rw [Finset.card_univ,mul_comm (↑(Fintype.card (Site n)):ℝ) (a (x,j))] at hs
  linarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeClosedCochain432
