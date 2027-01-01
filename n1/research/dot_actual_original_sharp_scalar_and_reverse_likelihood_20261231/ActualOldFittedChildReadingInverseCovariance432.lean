import ActualOldSignedNativeParentRadius432
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic

/-! Literal old Inverse (1) uses all L^4 child offsets, not a
single representative, and a normalized reading matrix. Signed
centered offsets are an exact permutation of those children.
This is a finite exact algebra receiver of the original fully
covariant OLD physical returned arrays, not a claim that the
complete local output or fitted history has been populated. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

def actualOldFittedChildSignedEquiv432(L:ℕ)(h:ActualFirstSignedChannel432):
    (Fin 4→Fin L)≃(Fin 4→Fin L) where
  toFun x j:=if h.2 (h.1.symm j) then x (h.1.symm j) else (x (h.1.symm j)).rev
  invFun x i:=if h.2 i then x (h.1 i) else (x (h.1 i)).rev
  left_inv x:=by
    funext i
    by_cases hi:h.2 i <;> simp [hi]
  right_inv x:=by
    funext j
    by_cases hj:h.2 (h.1.symm j) <;> simp [hj]

theorem actualOldFittedChildSignedCentered432(L:ℕ)(hodd:2*((L-1)/2)=L-1)
    (h:ActualFirstSignedChannel432)(x:Fin 4→Fin L)(i:Fin 4):
    ((actualOldFittedChildSignedEquiv432 L h x (h.1 i)).val:ℤ)-((L-1)/2:ℕ)=
      if h.2 i then ((x i).val:ℤ)-((L-1)/2:ℕ)
      else -(((x i).val:ℤ)-((L-1)/2:ℕ)):=by
  have hp:0<L:=by have h:=(x i).isLt; omega
  by_cases hi:h.2 i
  · simp [actualOldFittedChildSignedEquiv432,hi]
  · simp [actualOldFittedChildSignedEquiv432,hi,Fin.rev]
    omega

def actualOldFittedOrientationRing432(anti:Bool):ℂ→+*ℂ:=
  if anti then starRingEnd ℂ else RingHom.id ℂ

def actualOldFittedMatrixOrient432{A B:Type}(anti:Bool)(X:Matrix A B ℂ):Matrix A B ℂ:=
  X.map (actualOldFittedOrientationRing432 anti)

variable {A W:Type}[Fintype A][Fintype W][DecidableEq A][DecidableEq W]

/-- Literal Inverse (1) full physical child average of T_s U. -/
def actualOldFittedChildAverage432(L:ℕ)(X:(Fin 4→Fin L)→Matrix A W ℂ):Matrix A W ℂ:=
  ((L:ℂ)^4)⁻¹ • ∑d:Fin 4→Fin L,X d

def actualOldFittedReadMatrix432(L:ℕ)(P:Matrix W A ℂ)
    (X:(Fin 4→Fin L)→Matrix A W ℂ):Matrix W W ℂ:=
  P*actualOldFittedChildAverage432 L X

theorem actualOldFittedChildAverageOrient432(L:ℕ)(h:ActualFirstSignedChannel432)
    (anti:Bool)(X X':(Fin 4→Fin L)→Matrix A W ℂ)
    (F:Matrix A A ℂ)(R:Matrix W W ℂ)
    (hX:∀d,X' (actualOldFittedChildSignedEquiv432 L h d)*R=
      F*actualOldFittedMatrixOrient432 anti (X d)):
    actualOldFittedChildAverage432 L X' * R=
      F*actualOldFittedMatrixOrient432 anti (actualOldFittedChildAverage432 L X):=by
  classical
  have hsum:∑d:Fin 4→Fin L,X' d=
      ∑d:Fin 4→Fin L,X' (actualOldFittedChildSignedEquiv432 L h d):=
    (Equiv.sum_comp (actualOldFittedChildSignedEquiv432 L h) X').symm
  unfold actualOldFittedChildAverage432
  rw [hsum]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  simp_rw [hX]
  ext a w
  cases anti <;>
    simp [actualOldFittedMatrixOrient432,actualOldFittedOrientationRing432,Matrix.mul_apply,
      Finset.mul_sum,Finset.sum_mul,map_sum] <;> ring

/-- Reading intertwiner for the actual normalized parent average.
No independent average over a refitted child orientation. -/
theorem actualOldFittedReadMatrixOrient432(L:ℕ)(h:ActualFirstSignedChannel432)
    (anti:Bool)(X X':(Fin 4→Fin L)→Matrix A W ℂ)
    (P P':Matrix W A ℂ)(F:Matrix A A ℂ)(R:Matrix W W ℂ)
    (hX:∀d,X' (actualOldFittedChildSignedEquiv432 L h d)*R=
      F*actualOldFittedMatrixOrient432 anti (X d))
    (hP:P'*F=R*actualOldFittedMatrixOrient432 anti P):
    actualOldFittedReadMatrix432 L P' X' * R=
      R*actualOldFittedMatrixOrient432 anti (actualOldFittedReadMatrix432 L P X):=by
  unfold actualOldFittedReadMatrix432
  rw [Matrix.mul_assoc,actualOldFittedChildAverageOrient432 L h anti X X' F R hX,
    ←Matrix.mul_assoc,hP,Matrix.mul_assoc]
  congr 1
  ext i j
  simp [actualOldFittedMatrixOrient432,Matrix.mul_apply,map_sum,map_mul]

/-- If M is the true original reading matrix and I its true
two-sided inverse, the transported inverse obeys the same
semilinear intertwiner. Zero/division issues never arise. -/
theorem actualOldFittedInverseOrient432(anti:Bool)(M M' I I' R:Matrix W W ℂ)
    (hM:M'*R=R*actualOldFittedMatrixOrient432 anti M)
    (hI:M*I=1)(hI':I'*M'=1):
    I'*R=R*actualOldFittedMatrixOrient432 anti I:=by
  have hMI:actualOldFittedMatrixOrient432 anti M*actualOldFittedMatrixOrient432 anti I=1:=by
    have hm:=congrArg (actualOldFittedMatrixOrient432 anti) hI
    rw [←show actualOldFittedMatrixOrient432 anti (M*I)=
      actualOldFittedMatrixOrient432 anti M*actualOldFittedMatrixOrient432 anti I by
        ext i j; simp [actualOldFittedMatrixOrient432,Matrix.mul_apply,map_sum,map_mul]] at hm
    simpa [actualOldFittedMatrixOrient432] using hm
  calc
    I'*R=I'*(R*(actualOldFittedMatrixOrient432 anti M*actualOldFittedMatrixOrient432 anti I)):=by rw [hMI,Matrix.mul_one]
    _=I'*(M'*R)*actualOldFittedMatrixOrient432 anti I:=by rw [hM];simp [Matrix.mul_assoc]
    _=R*actualOldFittedMatrixOrient432 anti I:=by rw [←Matrix.mul_assoc,hI',Matrix.one_mul]
/-- Exact original U_s=B_s M_s^{-1}, after the *same* child
average and reading inverse. This transfers both proper and anti
maps without replacing the fitted orientation or actual history. -/
theorem actualOldFittedNormalizedColumnOrient432(anti:Bool)
    (B B':Matrix A W ℂ)(I I' R:Matrix W W ℂ)(F:Matrix A A ℂ)
    (hB:B'*R=F*actualOldFittedMatrixOrient432 anti B)
    (hInv:I'*R=R*actualOldFittedMatrixOrient432 anti I):
    (B'*I')*R=F*actualOldFittedMatrixOrient432 anti (B*I):=by
  rw [Matrix.mul_assoc,hInv,←Matrix.mul_assoc,hB,Matrix.mul_assoc]
  congr 1
  ext i j
  simp [actualOldFittedMatrixOrient432,Matrix.mul_apply,map_sum,map_mul]
/-- Actual chronological inverse orientation, finest-left
as literal Inverse (6)/(7), one inverse per existing step. -/
def actualOldFittedOrderedInverse432:List (Matrix W W ℂ)→Matrix W W ℂ
  | []=>1
  | I::rest=>actualOldFittedOrderedInverse432 rest*I

theorem actualOldFittedOrderedInverseOrient432(anti:Bool)(R:Matrix W W ℂ)
    (a b:List (Matrix W W ℂ))
    (h:a.length=b.length)
    (hI:∀i:Fin a.length,b.get ⟨i.val,h ▸ i.isLt⟩*R=
      R*actualOldFittedMatrixOrient432 anti (a.get i)):
    actualOldFittedOrderedInverse432 b*R=
      R*actualOldFittedMatrixOrient432 anti (actualOldFittedOrderedInverse432 a):=by
  induction a generalizing b with
  | nil=>
    have hb:b=[]:=List.length_eq_zero_iff.mp (by simpa using h.symm)
    simp [hb,actualOldFittedOrderedInverse432,actualOldFittedMatrixOrient432]
  | cons I rest ih=>
    cases b with
    | nil=>simp at h
    | cons I' rest'=>
      have h0:I'*R=R*actualOldFittedMatrixOrient432 anti I:=by simpa using hI ⟨0,by simp⟩
      have hl:rest.length=rest'.length:=by simpa using h
      have ht:∀i:Fin rest.length,rest'.get ⟨i.val,hl ▸ i.isLt⟩*R=
        R*actualOldFittedMatrixOrient432 anti (rest.get i):=by
        intro i;simpa using hI i.succ
      simp only [actualOldFittedOrderedInverse432]
      rw [Matrix.mul_assoc,h0,←Matrix.mul_assoc,ih rest' hl ht,Matrix.mul_assoc]
      congr 1
      ext i j
      simp [actualOldFittedMatrixOrient432,Matrix.mul_apply,map_sum,map_mul]
end
end Step17Source.Occupied.Marked