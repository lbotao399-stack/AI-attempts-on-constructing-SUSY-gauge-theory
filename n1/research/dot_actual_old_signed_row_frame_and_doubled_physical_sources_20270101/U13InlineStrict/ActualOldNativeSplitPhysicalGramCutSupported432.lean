import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! Positive row/column error propagation for the exact physical
uncut Gram. Mixed row/column scales are kept separate until their
product, so L^-2 and L^2 cancel; no volume operator norm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix

theorem actualOldNativeRealGramCutSupportedRowDifference432 {I J:Type}[Fintype I][Fintype J]
    (A A0:Matrix I J ℝ)(R0 C dR dC:ℝ)(j:J)
    (hC:∑i:I,|A i j|≤C)
    (hR0:∀i,∑k:J,|A0 i k|≤R0)
    (hdR:∀i,A i j≠0→∑k:J,|A i k-A0 i k|≤dR)
    (hdC:∑i:I,|A i j-A0 i j|≤dC)
    (hR0pos:0≤R0)(hdRpos:0≤dR):
    ∑k:J,|(A.transpose*A-A0.transpose*A0) j k|≤C*dR+dC*R0:=by
  let E:=A-A0
  have he:A.transpose*A-A0.transpose*A0=A.transpose*E+E.transpose*A0:=by
    unfold E
    rw [Matrix.transpose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  have hFirst:∑k:J,|(A.transpose*E) j k|≤C*dR:=by
    calc
      _≤∑k:J,∑i:I,|A i j| * |E i k|:=by
        apply Finset.sum_le_sum
        intro k _
        rw [Matrix.mul_apply]
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i=>A i j*E i k) Finset.univ
      _=∑i:I,|A i j| * (∑k:J,|E i k|):=by rw [Finset.sum_comm];simp_rw [Finset.mul_sum]
      _≤∑i:I,|A i j| * dR:=by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi:A i j=0
        · simp [hi]
        · exact mul_le_mul_of_nonneg_left (hdR i hi) (abs_nonneg _)
      _≤C*dR:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hC hdRpos
  have hSecond:∑k:J,|(E.transpose*A0) j k|≤dC*R0:=by
    calc
      _≤∑k:J,∑i:I,|E i j| * |A0 i k|:=by
        apply Finset.sum_le_sum
        intro k _
        rw [Matrix.mul_apply]
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun i=>E i j*A0 i k) Finset.univ
      _=∑i:I,|E i j| * (∑k:J,|A0 i k|):=by rw [Finset.sum_comm];simp_rw [Finset.mul_sum]
      _≤∑i:I,|E i j| * R0:=Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hR0 i) (abs_nonneg _))
      _≤dC*R0:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hdC hR0pos
  rw [he]
  calc
    _≤(∑k:J,|(A.transpose*E) j k|)+(∑k:J,|(E.transpose*A0) j k|):=by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun k _=>abs_add_le _ _)
    _≤_:=add_le_add hFirst hSecond

theorem actualOldNativeSplitPhysicalGramCutSupported432 {F B K C:Type}
    [Fintype F][Fintype B][Fintype K][Fintype C][DecidableEq C]
    (M M0:Matrix (F⊕B) C ℝ)(N N0:Matrix K C ℝ)
    (hFlat:M0.transpose*M0+N0.transpose*N0=1)
    (q:C)(Rf Cf dRf dCf Rb Cb dRb dCb Rn Cn dRn dCn:ℝ)
    (hRf:∀p:F,∑j:C,|M0 (.inl p) j|≤Rf)
    (hCf:∑p:F,|M (.inl p) q|≤Cf)
    (hdRf:∀p:F,M (.inl p) q≠0→∑j:C,|M (.inl p) j-M0 (.inl p) j|≤dRf)
    (hdCf:∑p:F,|M (.inl p) q-M0 (.inl p) q|≤dCf)
    (hRb:∀p:B,∑j:C,|M0 (.inr p) j|≤Rb)
    (hCb:∑p:B,|M (.inr p) q|≤Cb)
    (hdRb:∀p:B,M (.inr p) q≠0→∑j:C,|M (.inr p) j-M0 (.inr p) j|≤dRb)
    (hdCb:∑p:B,|M (.inr p) q-M0 (.inr p) q|≤dCb)
    (hRn:∀p:K,∑j:C,|N0 p j|≤Rn)
    (hCn:∑p:K,|N p q|≤Cn)
    (hdRn:∀p:K,N p q≠0→∑j:C,|N p j-N0 p j|≤dRn)
    (hdCn:∑p:K,|N p q-N0 p q|≤dCn)
    (hf:0≤Rf)(hdf:0≤dRf)(hb:0≤Rb)(hdb:0≤dRb)(hn:0≤Rn)(hdn:0≤dRn):
    ∑j:C,|((1:Matrix C C ℝ)-M.transpose*M-N.transpose*N) q j|≤
      Cf*dRf+dCf*Rf+(Cb*dRb+dCb*Rb)+(Cn*dRn+dCn*Rn):=by
  let Mf:Matrix F C ℝ:=fun p q=>M (.inl p) q
  let Mf0:Matrix F C ℝ:=fun p q=>M0 (.inl p) q
  let Mb:Matrix B C ℝ:=fun p q=>M (.inr p) q
  let Mb0:Matrix B C ℝ:=fun p q=>M0 (.inr p) q
  have hM:M.transpose*M=Mf.transpose*Mf+Mb.transpose*Mb:=by
    ext q j
    simp [Matrix.mul_apply,Fintype.sum_sum_type,Mf,Mb]
  have hM0:M0.transpose*M0=Mf0.transpose*Mf0+Mb0.transpose*Mb0:=by
    ext q j
    simp [Matrix.mul_apply,Fintype.sum_sum_type,Mf0,Mb0]
  have hfPrice:=actualOldNativeRealGramCutSupportedRowDifference432 Mf Mf0 Rf Cf dRf dCf q hCf hRf hdRf hdCf hf hdf
  have hbPrice:=actualOldNativeRealGramCutSupportedRowDifference432 Mb Mb0 Rb Cb dRb dCb q hCb hRb hdRb hdCb hb hdb
  have hnPrice:=actualOldNativeRealGramCutSupportedRowDifference432 N N0 Rn Cn dRn dCn q hCn hRn hdRn hdCn hn hdn
  have he:(1:Matrix C C ℝ)-M.transpose*M-N.transpose*N=
      -((Mf.transpose*Mf-Mf0.transpose*Mf0)+(Mb.transpose*Mb-Mb0.transpose*Mb0)+(N.transpose*N-N0.transpose*N0)):=by
    rw [←hFlat,hM,hM0]
    abel
  rw [he]
  simp only [Matrix.neg_apply,abs_neg,Matrix.add_apply]
  calc
    _≤(∑j:C,|(Mf.transpose*Mf-Mf0.transpose*Mf0) q j|)+
      (∑j:C,|(Mb.transpose*Mb-Mb0.transpose*Mb0) q j|)+
      (∑j:C,|(N.transpose*N-N0.transpose*N0) q j|):=by
      simp_rw [←Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun j _=>(abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl))
    _≤_:= (add_le_add (add_le_add hfPrice hbPrice) hnPrice).trans_eq (by ring)

theorem actualOldNativeMixedGramScaleCancel432(L R R0 dR dC:ℝ)(hL:0<L):
    (L^2*dC)*(R/L^2)+(L^2*R0)*(dR/L^2)=dC*R+R0*dR:=by
  field_simp [hL.ne'] <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSplitPhysicalGramCutSupported432
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedGramScaleCancel432
