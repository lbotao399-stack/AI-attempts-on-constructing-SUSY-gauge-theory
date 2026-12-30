import OriginalActualHeldScorePrice432
import Mathlib.Tactic
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualHeldLocalTracePrice432
open OriginalActualHeldScorePrice432 OriginalActualHeldInverseQuadraticScore432
variable {I:Type*} [Fintype I]
def entryMass (C:Matrix I I ℝ):ℝ:=∑ i,∑ j,|C i j|
theorem entryMass_nonneg (C:Matrix I I ℝ):0≤entryMass C:=by
  exact Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _
theorem rc_entry {A:Matrix I I ℝ} {a:ℝ} (hA:RC A a) (i j:I):|A i j|≤a:=
  (Finset.single_le_sum (fun k _=>abs_nonneg (A i k)) (Finset.mem_univ j)).trans (hA.row i)
theorem localized_trace {A C:Matrix I I ℝ} {a:ℝ} (hA:RC A a):
    |Matrix.trace (A*C)|≤a*entryMass C:=by
  unfold Matrix.trace entryMass
  simp only [diag_apply,mul_apply]
  calc
    _≤∑ i:I,∑ j:I,|A i j| * |C j i|:=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j:I=>A i j*C j i) Finset.univ
    _≤∑ i:I,∑ j:I,a*|C j i|:=by
      exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (rc_entry hA i j) (abs_nonneg _)
    _=_:=by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
theorem localized_ordered_trace {A C B:Matrix I I ℝ} {a b:ℝ}
    (hA:RC A a) (hB:RC B b):
    |Matrix.trace (A*C*B)|≤b*a*entryMass C:=by
  rw [Matrix.trace_mul_comm (A*C) B,←Matrix.mul_assoc]
  exact localized_trace (rc_mul hB hA)
theorem localized_first_score_price (a:ℂ) {Q C':Matrix I I ℝ} {K D V:ℝ}
    (hQ:RC Q K) (hC:RC C' D) (_hv:0≤V) (z u:I→ℝ)
    (hvel:energy u≤V*(1+energy z)):
    ‖heldScore a Q C' z u‖≤
      (K*entryMass C'/2+‖a‖*(K*(1+V)+K*D*K))*(1+energy z):=by
  have hz:0≤energy z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have htr:=localized_trace hQ (C:=C')
  have hq:=actual_qdot_price hQ hC z u
  have hq':|qdot Q (-(Q*C'*Q)) z u|≤(K*(1+V)+K*D*K)*(1+energy z):=by
    apply hq.trans
    have h1:=mul_le_mul_of_nonneg_left hvel hQ.nonneg
    nlinarith [mul_nonneg hQ.nonneg (show 0≤1 by norm_num),
      mul_nonneg (mul_nonneg (mul_nonneg hQ.nonneg hC.nonneg) hQ.nonneg) (show 0≤1 by norm_num)]
  unfold heldScore
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,norm_div,norm_neg,norm_one,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  have h1:=mul_le_mul_of_nonneg_left htr (show 0≤(1:ℝ)/2 by norm_num)
  have h2:=mul_le_mul_of_nonneg_left hq' (norm_nonneg a)
  have hc:0≤K*entryMass C'/2:=div_nonneg (mul_nonneg hQ.nonneg (entryMass_nonneg C')) (by norm_num)
  nlinarith [mul_nonneg hc hz]


end XuGap.OriginalActualHeldLocalTracePrice432
#print axioms XuGap.OriginalActualHeldLocalTracePrice432.entryMass_nonneg
#print axioms XuGap.OriginalActualHeldLocalTracePrice432.rc_entry
#print axioms XuGap.OriginalActualHeldLocalTracePrice432.localized_trace
#print axioms XuGap.OriginalActualHeldLocalTracePrice432.localized_ordered_trace
#print axioms XuGap.OriginalActualHeldLocalTracePrice432.localized_first_score_price
