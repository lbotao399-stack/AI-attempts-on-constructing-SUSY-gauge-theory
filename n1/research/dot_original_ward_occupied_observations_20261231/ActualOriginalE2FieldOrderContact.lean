import ActualOriginalCurrentEquationBareRead
import XuGap.WardMultiplier
import XuGap.Sprint01TripleContact
import XuGap.EquationDeletions

/-! Original field-order raw-to-centered two-slot operation,
using literal old N=C^-1=-charge, not source-order tilt.
The exact expansion below retains every external deletion on
the same arbitrary actual follower Bra. Contract by the literal
A=charge*Ddot only in the actual field equation. Native source
candidate; derivative-of-shear and integrated bounds separate. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
open XuGap.Measured
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def actualFieldOrderN (n:ℕ):Op n:= -charge

def actualFieldOrderRawLetter (i:Slot n)(F:Bra (Slot n)):Bra (Slot n):=
  gen (axis i)*F-leftErase (actualFieldOrderN n i) F

theorem actualFieldOrderNCharge (B:Op n):
    actualFieldOrderN n*(charge*B)=B:=by
  unfold actualFieldOrderN
  rw [←mul_assoc,charge_inverse,one_mul]

theorem actualFieldOrderNTranspose:
    (actualFieldOrderN n)ᵀ= -actualFieldOrderN n:=by
  simp [actualFieldOrderN,charge_transpose]

/-- Exact full ordered two-raw-slot action after centered contact
cancellation. Includes the internal contact −N_jk and all true
single/double external deletion operations, in their order. -/
theorem actualFieldOrderRawPair (j k:Slot n)(F:Bra (Slot n)):
    actualFieldOrderRawLetter j (actualFieldOrderRawLetter k F)=
      gen (axis j)*gen (axis k)*F-
      (actualFieldOrderN n j k) • F-
      gen (axis j)*leftErase (actualFieldOrderN n k) F+
      gen (axis k)*leftErase (actualFieldOrderN n j) F+
      leftErase (actualFieldOrderN n j) (leftErase (actualFieldOrderN n k) F):=by
  have h:(actualFieldOrderN n j) ⬝ᵥ axis k=actualFieldOrderN n j k:=by
    simp [dotProduct,axis,Pi.single_apply]
  unfold actualFieldOrderRawLetter
  rw [mul_sub,map_sub,leftErase_step,h,mul_assoc]
  abel

/-- Exact two external deletion signs for first local active field.
If neither deletion hits a follower field, nothing survives;
the local one-slot trace belongs to the single deletion above. -/
theorem actualFieldOrderDoubleLocal (a b i:Slot n)(W:Bra (Slot n)):
    leftErase (axis a) (leftErase (axis b) (gen (axis i)*W))=
      (if b=i then (1:ℂ) else 0) • leftErase (axis a) W-
      (if a=i then (1:ℂ) else 0) • leftErase (axis b) W+
      gen (axis i)*leftErase (axis a) (leftErase (axis b) W):=by
  have h (u:Slot n):axis u ⬝ᵥ axis i=if u=i then (1:ℂ) else 0:=by
    simp [dotProduct,axis,Pi.single_apply]
  rw [leftErase_step,h,map_sub,map_smul,leftErase_step,h]
  abel

/-- Full internal trace contraction from the ACTUAL skew charge
inverse and physical Ddot. Same scalar coefficient of R(9a).
No restriction of trace to a marked site or an on-shell block. -/
theorem actualFieldOrderInternalTrace (B:Op n):
    ∑j:Slot n,∑k:Slot n,
      (charge*B : Op n) j k * actualFieldOrderN n j k =
      -Matrix.trace B:=by
  calc
    _ = ∑k:Slot n,∑j:Slot n,
        (charge*B : Op n) j k * actualFieldOrderN n j k := Finset.sum_comm
    _ = -∑k:Slot n,∑j:Slot n,
        actualFieldOrderN n k j*(charge*B : Op n) j k := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hh:=congrFun (congrFun (actualFieldOrderNTranspose (n:=n)) k) j
      change actualFieldOrderN n j k= -actualFieldOrderN n k j at hh
      rw [hh]
      ring
    _ = -Matrix.trace B := by
      rw [←actualFieldOrderNCharge B]
      simp [Matrix.trace,Matrix.mul_apply]

/-- Exact scalar coefficient of the complete one-slot local
contact from the ordered raw pair on c_i W. The negative of the
native Sprint01TripleContact.internal is precisely the FIELD-order
contact here, yielding +trace B and −2B row. -/
def actualOldLocalSingleCoefficient (i j k l:Slot n):ℂ:=
  -(actualFieldOrderN n j k)*(if i=l then 1 else 0)-
  (actualFieldOrderN n k i)*(if j=l then 1 else 0)+
  (actualFieldOrderN n j i)*(if k=l then 1 else 0)

theorem actualOldLocalSingleContract (e:Even n)(B:Op n)
    (hB:∀j k,(charge*B : Op n) j k= -(charge*B : Op n) k j)
    (i l:Slot n):
    XuGap.Sprint01.contract (fun j k=>(charge*B : Op n) j k)
      (fun j k=>actualOldLocalSingleCoefficient i j k l)=
      Matrix.trace B*(if i=l then 1 else 0)-2*B i l:=by
  let N:=actualFieldOrderN n
  let A:Slot n→Slot n→ℂ:=fun j k=>(charge*B : Op n) j k
  let P:Slot n→Slot n→ℂ:=fun _ k=>if k=l then 1 else 0
  have h:= (XuGap.Sprint01.overlapKernel e B hB).internal P i i
  change XuGap.Sprint01.contract A
    (fun j k=>N i j*P i k-N i k*P i j+N j k*P i i)=_ at h
  have he (j k:Slot n):
      actualOldLocalSingleCoefficient i j k l=
        -(N i j*P i k-N i k*P i j+N j k*P i i):=by
    have hs (a b:Slot n):N a b= -N b a:=by
      have hh:=congrFun (congrFun (actualFieldOrderNTranspose (n:=n)) b) a
      exact hh
    unfold actualOldLocalSingleCoefficient
    change -N j k*P i i-N k i*P i j+N j i*P i k=_
    rw [hs k i,hs j i]
    ring
  simp_rw [he,XuGap.Sprint01.contract,mul_neg,Finset.sum_neg_distrib]
  rw [←show XuGap.Sprint01.contract A
      (fun j k=>N i j*P i k-N i k*P i j+N j k*P i i)=_ from h]
  simp [XuGap.Sprint01.singleRow,XuGap.Sprint01.tr,
    XuGap.Sprint01.dotRow,P,Matrix.trace]

end XuGap.ActualMicroscopicRowsU01
