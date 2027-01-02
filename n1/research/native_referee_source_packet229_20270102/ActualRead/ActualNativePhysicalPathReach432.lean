import ActualOldNativeBareCutHullLocalRecovered432
import ActualOldNativeFirstPathShapes432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {m:ℕ}[NeZero m]{I J K Read:Type}
structure ActualNativePhysicalPathReach432(A:ActualCountableColorPath I J Read)
    (f:I→NativeSite m)(g:J→NativeSite m)(s:Read→NativeSite m)(a:ℝ) where
  len:∀i j,A.Path i j→ℕ
  weight:∀i j p,A.weight i j p=Real.exp (a*(len i j p:ℝ))
  endpoints:∀i j p,A.coeff i j p≠0→nativeSupDist (f i) (g j)≤4*len i j p
  left:∀i j p,A.coeff i j p≠0→∀e∈A.reads i j p,nativeSupDist (f i) (s e)≤4*len i j p
  right:∀i j p,A.coeff i j p≠0→∀e∈A.reads i j p,nativeSupDist (g j) (s e)≤4*len i j p
namespace ActualNativePhysicalPathReach432
variable {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
  {f:I→NativeSite m}{g:J→NativeSite m}{h:K→NativeSite m}{s:Read→NativeSite m}{a:ℝ}
def mul (u:ActualNativePhysicalPathReach432 A f g s a)(v:ActualNativePhysicalPathReach432 B g h s a):
    ActualNativePhysicalPathReach432 (A.mul B) f h s a where
  len i k p:=u.len i p.1 p.2.1+v.len p.1 k p.2.2
  weight i k p:=by
    change A.weight i p.1 p.2.1*B.weight p.1 k p.2.2=_
    rw [u.weight,v.weight,←Real.exp_add]
    congr 1
    push_cast;ring
  endpoints i k p hp:=by
    have hA:A.coeff i p.1 p.2.1≠0:=fun he=>hp (by change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=0;rw [he,zero_mul])
    have hB:B.coeff p.1 k p.2.2≠0:=fun he=>hp (by change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=0;rw [he,mul_zero])
    exact (actualOldNativeWeakSupTriangle432 _ (g p.1) _).trans (by
      have h1:=u.endpoints i p.1 p.2.1 hA
      have h2:=v.endpoints p.1 k p.2.2 hB
      omega)
  left i k p hp e he:=by
    have hA:A.coeff i p.1 p.2.1≠0:=fun he=>hp (by change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=0;rw [he,zero_mul])
    have hB:B.coeff p.1 k p.2.2≠0:=fun he=>hp (by change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=0;rw [he,mul_zero])
    rcases List.mem_append.mp he with he|he
    · have h1:=u.left i p.1 p.2.1 hA e he
      omega
    · refine (actualOldNativeWeakSupTriangle432 _ (g p.1) _).trans ?_
      have h1:=u.endpoints i p.1 p.2.1 hA
      have h2:=v.left p.1 k p.2.2 hB e he
      omega
  right i k p hp e he:=by
    have hA:A.coeff i p.1 p.2.1≠0:=fun he=>hp (by change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=0;rw [he,zero_mul])
    have hB:B.coeff p.1 k p.2.2≠0:=fun he=>hp (by change A.coeff i p.1 p.2.1*B.coeff p.1 k p.2.2=0;rw [he,mul_zero])
    rcases List.mem_append.mp he with he|he
    · refine (actualOldNativeWeakSupTriangle432 _ (g p.1) _).trans ?_
      rw [actualOldNativeWeakSupSymm432 (h k) (g p.1)]
      have h1:=v.endpoints p.1 k p.2.2 hB
      have h2:=u.right i p.1 p.2.1 hA e he
      omega
    · have h1:=v.right p.1 k p.2.2 hB e he
      omega
def add {B:ActualCountableColorPath I J Read}(u:ActualNativePhysicalPathReach432 A f g s a)
    (v:ActualNativePhysicalPathReach432 B f g s a):ActualNativePhysicalPathReach432 (A.add B) f g s a where
  len i j p:=match p with
    | .inl p=>u.len i j p
    | .inr p=>v.len i j p
  weight i j p:=by cases p with | inl p=>exact u.weight i j p | inr p=>exact v.weight i j p
  endpoints i j p hn:=by cases p with | inl p=>exact u.endpoints i j p hn | inr p=>exact v.endpoints i j p hn
  left i j p hn e he:=by cases p with | inl p=>exact u.left i j p hn e he | inr p=>exact v.left i j p hn e he
  right i j p hn e he:=by cases p with | inl p=>exact u.right i j p hn e he | inr p=>exact v.right i j p hn e he
def scale (u:ActualNativePhysicalPathReach432 A f g s a)(z:ℂ):ActualNativePhysicalPathReach432 (A.scale z) f g s a where
  len:=u.len
  weight:=u.weight
  endpoints i j p hn:=u.endpoints i j p (fun he=>hn (by change z•A.coeff i j p=0;rw [he,smul_zero]))
  left i j p hn:=u.left i j p (fun he=>hn (by change z•A.coeff i j p=0;rw [he,smul_zero]))
  right i j p hn:=u.right i j p (fun he=>hn (by change z•A.coeff i j p=0;rw [he,smul_zero]))
def adj (u:ActualNativePhysicalPathReach432 A f g s a):ActualNativePhysicalPathReach432 A.adj g f s a where
  len j i p:=u.len i j p
  weight j i p:=u.weight i j p
  endpoints j i p hn:=by
    rw [actualOldNativeWeakSupSymm432 (g j) (f i)]
    exact u.endpoints i j p (fun he=>hn (by change (A.coeff i j p)ᴴ=0;rw [he,Matrix.conjTranspose_zero]))
  left j i p hn e he:=u.right i j p (fun he=>hn (by change (A.coeff i j p)ᴴ=0;rw [he,Matrix.conjTranspose_zero])) e
    (by simpa [ActualCountableColorPath.adj] using he)
  right j i p hn e he:=u.left i j p (fun he=>hn (by change (A.coeff i j p)ᴴ=0;rw [he,Matrix.conjTranspose_zero])) e
    (by simpa [ActualCountableColorPath.adj] using he)
def one [DecidableEq I](f:I→NativeSite m)(s:Read→NativeSite m)(a:ℝ):
    ActualNativePhysicalPathReach432 (ActualCountableColorPath.one:ActualCountableColorPath I I Read) f f s a where
  len _ _ _:=0
  weight _ _ _:=by simp [ActualCountableColorPath.one]
  endpoints i j p hn:=by
    classical
    have h:i=j:=by by_contra h;exact hn (by simp [ActualCountableColorPath.one,h])
    subst j
    change nativeSupDist (f i) (f i)≤0
    apply Nat.find_min' (existsRadius (f i) (f i))
    refine ⟨fun _=>0,?_,?_⟩
    · funext j
      change f i j+((0:ℤ):ZMod m)=f i j
      simp
    · intro j
      norm_num
  left i j p hn e he:=by simp [ActualCountableColorPath.one] at he
  right i j p hn e he:=by simp [ActualCountableColorPath.one] at he
def pow [DecidableEq I]{A:ActualCountableColorPath I I Read}{f:I→NativeSite m}
    (u:ActualNativePhysicalPathReach432 A f f s a):
    ∀k,ActualNativePhysicalPathReach432 (A.pow k) f f s a
  | 0=>one f s a
  | k+1=>u.mul (pow u k)
def series(c:ℕ→ℂ){A:ℕ→ActualCountableColorPath I J Read}
    (u:∀k,ActualNativePhysicalPathReach432 (A k) f g s a):
    ActualNativePhysicalPathReach432 (ActualCountableColorPath.series c A) f g s a where
  len i j p:=(u p.1).len i j p.2
  weight i j p:=(u p.1).weight i j p.2
  endpoints i j p hn:=((u p.1).scale (c p.1)).endpoints i j p.2 hn
  left i j p hn:=((u p.1).scale (c p.1)).left i j p.2 hn
  right i j p hn:=((u p.1).scale (c p.1)).right i j p.2 hn
end ActualNativePhysicalPathReach432
theorem actualNativePhysicalReachLengthEq432 {A B:ActualCountableColorPath I J Read}
    {f:I→NativeSite m}{g:J→NativeSite m}{s:Read→NativeSite m}{a:ℝ}
    (u:ActualNativePhysicalPathReach432 A f g s a)(v:ActualNativePhysicalPathReach432 B f g s a)
    (h:ActualOldNativeFixedCountableShape432 A B)(ha:0<a)(i:I)(j:J)(p:A.Path i j):
    u.len i j p=v.len i j (h.shape i j p):=by
  have he:=h.sameWeight i j p
  rw [u.weight,v.weight] at he
  have hlen:=mul_left_cancel₀ ha.ne' (Real.exp_injective he)
  exact_mod_cast hlen
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualNativePhysicalPathReach432.mul
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalReachLengthEq432
