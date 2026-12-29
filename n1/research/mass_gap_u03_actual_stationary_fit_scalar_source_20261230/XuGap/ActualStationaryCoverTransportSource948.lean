import XuGap.ActualStationaryCoverTransportDefect948
import XuGap.ActualStationaryCoverPowers948
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! Exact free convolution cancellation on the integer cover.
Actual QColor and true physical transport are the literal
specialization; the grouped defect is the actual square minus
one BEFORE any periodization. -/
noncomputable section
namespace XuGap.ActualStationaryCoverTransportSource948
open XuGap.ActualStationaryCoverGenericGroup948
open XuGap.ActualStationaryCoverProduct948
open XuGap.ActualStationaryCoverTransportDefect948
open XuGap.ActualStationaryCoverPowers948
variable {I L A:Type*} [AddCommGroup L] [DecidableEq L]
  [NormedRing A] [CompleteSpace A]

def transported (K:L→A) (T:I→L→A) (x:I) (r:L):A:=K r*T x r

omit [AddCommGroup L] [DecidableEq L] [CompleteSpace A] in
theorem transported_bound (w:L→ℝ) (hw:∀r,1≤w r)
    (K:L→A) (T:I→L→A) (hT:∀x r,‖T x r‖≤1) (C:ℝ)
    (hK:Summable (fun r:L=>w r*‖K r‖)) (hC:(∑'r,w r*‖K r‖)≤C):
    CoverBound w (transported K T) C:=by
  intro x
  have h (r:L):w r*‖transported K T x r‖≤w r*‖K r‖:=by
    unfold transported
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hw r))
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hT x r) (norm_nonneg _)).trans_eq (mul_one _))
  have hs:=Summable.of_nonneg_of_le (fun r=>mul_nonneg (zero_le_one.trans (hw _)) (norm_nonneg _)) h hK
  exact ⟨hs,(hs.tsum_le_tsum h hK).trans hC⟩

set_option maxHeartbeats 1500000 in
theorem transported_square_defect (shift:I→L→I) (K:L→A) (T:I→L→A)
    (hT:∀x r,‖T x r‖≤1) (hT0:∀x,T x 0=1)
    (hK:Summable (fun r:L=>‖K r‖))
    (hFlat:∀d,(∑'r:L,K r*K (d-r))=if d=0 then 1 else 0)
    (hComm:∀x r s,Commute (T x r) (K s))
    (x:I) (d:L):
    coverMul shift (transported K T) (transported K T) x d-oneCover x d=
      grouped (transportTerm shift K T x) d:=by
  let f(r:L):A:=K r*K (d-r)*(T x r*T (shift x r) (d-r))
  let g(r:L):A:=K r*K (d-r)*T x d
  let C:ℝ:=∑'r:L,‖K r‖
  have hC(r:L):‖K r‖≤C:=hK.le_tsum _ (fun _ _=>norm_nonneg _)
  have hpair(r:L):‖K r*K (d-r)‖≤‖K r‖*C:=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  have hsF:Summable f:=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hK.mul_right C)
    intro r
    have ht:‖T x r*T (shift x r) (d-r)‖≤1:=
      (norm_mul_le _ _).trans ((mul_le_mul (hT x r) (hT _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    exact ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (mul_one _))).trans (hpair r)
  have hsG:Summable g:=by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ (hK.mul_right C)
    intro r
    exact ((norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (hT x d) (norm_nonneg _)).trans_eq (mul_one _))).trans (hpair r)
  have hf:coverMul shift (transported K T) (transported K T) x d=∑'r,f r:=by
    unfold coverMul grouped
    apply tsum_congr
    intro r
    simp only [Prod.fst,Prod.snd,transported,f]
    calc
      _=K r*(T x r*K (d-r))*T (shift x r) (d-r):=by noncomm_ring
      _=_:=by rw [(hComm x r (d-r)).eq];noncomm_ring
  have hg:∑'r,g r=oneCover x d:=by
    unfold g
    have hsQ:Summable (fun r:L=>K r*K (d-r)):=Summable.of_norm
      (Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hpair (hK.mul_right C))
    rw [hsQ.tsum_mul_right,hFlat]
    by_cases hd:d=0
    · subst d; simp [oneCover,hT0]
    · simp [oneCover,hd]
  rw [hf,←hg,←hsF.tsum_sub hsG]
  unfold grouped
  apply tsum_congr
  intro r
  simp only [f,g,transportTerm,Prod.fst,Prod.snd]
  rw [show r+(d-r)=d by abel,mul_sub]

end XuGap.ActualStationaryCoverTransportSource948
end
#print axioms XuGap.ActualStationaryCoverTransportSource948.transported_bound
#print axioms XuGap.ActualStationaryCoverTransportSource948.transported_square_defect
