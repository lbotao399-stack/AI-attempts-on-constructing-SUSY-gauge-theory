import OriginalActualHeldInverseQuadraticScore432
import Mathlib.Tactic.Linarith

/-! The actual held derivative expression has a polynomial bound
from the true selected covariance, inverse row/column, and held
velocity source. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualHeldScorePrice432
open XuGap.OriginalActualHeldInverseQuadraticScore432
variable {I:Type*} [Fintype I]

structure RC (A:Matrix I I ℝ) (b:ℝ):Prop where
  nonneg:0≤b
  row:∀ i,∑ j,|A i j|≤b
  col:∀ j,∑ i,|A i j|≤b

theorem rc_mul {A B:Matrix I I ℝ} {a b:ℝ} (hA:RC A a) (hB:RC B b):RC (A*B) (a*b):=by
  refine ⟨mul_nonneg hA.nonneg hB.nonneg,?_,?_⟩
  · intro i
    calc
      _≤∑ k:I,∑ j:I,|A i j| * |B j k|:=by
        apply Finset.sum_le_sum
        intro k _
        rw [Matrix.mul_apply]
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j:I=>A i j*B j k) Finset.univ
      _=∑ j:I,|A i j| * (∑ k:I,|B j k|):=by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _≤∑ j:I,|A i j| * b:=Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hB.row j) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA.row i) hB.nonneg
  · intro k
    calc
      _≤∑ i:I,∑ j:I,|A i j| * |B j k|:=by
        apply Finset.sum_le_sum
        intro i _
        rw [Matrix.mul_apply]
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j:I=>A i j*B j k) Finset.univ
      _=∑ j:I,(∑ i:I,|A i j|)* |B j k|:=by rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _≤∑ j:I,a* |B j k|:=Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (hA.col j) (abs_nonneg _)
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hB.col k) hA.nonneg

theorem rc_neg {A:Matrix I I ℝ} {a:ℝ} (h:RC A a):RC (-A) a:=by
  exact ⟨h.nonneg,fun i=>by simpa using h.row i,fun i=>by simpa using h.col i⟩

def energy (z:I→ℝ):ℝ:=∑ i,(z i)^2

def cross (A:Matrix I I ℝ) (z u:I→ℝ):ℝ:=∑ i,∑ j,z i*A i j*u j

theorem cross_price {A:Matrix I I ℝ} {K:ℝ} (h:RC A K) (z u:I→ℝ):
    |cross A z u|≤K/2*(energy z+energy u):=by
  have hentry (i j:I): |z i*A i j*u j|≤|A i j| * ((z i)^2+(u j)^2)/2:=by
    rw [abs_mul,abs_mul]
    have h1:2* |z i| * |u j|≤(z i)^2+(u j)^2:=by
      nlinarith [sq_nonneg (|z i|-|u j|),sq_abs (z i),sq_abs (u j)]
    have h2:=mul_le_mul_of_nonneg_left h1 (abs_nonneg (A i j))
    linarith [show
      2*(|z i| * |A i j| * |u j|)=|A i j| * (2* |z i| * |u j|) by ring]
  have hr:∑ i:I,∑ j:I,|A i j| * (z i)^2≤K*energy z:=by
    simp only [←Finset.sum_mul,energy,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (h.row i) (sq_nonneg _)
  have hc:∑ i:I,∑ j:I,|A i j| * (u j)^2≤K*energy u:=by
    rw [Finset.sum_comm]
    simp only [←Finset.sum_mul,energy,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (h.col j) (sq_nonneg _)
  unfold cross
  calc
    _≤∑ i:I,∑ j:I,|z i*A i j*u j|:=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _≤∑ i:I,∑ j:I,|A i j| * ((z i)^2+(u j)^2)/2:=
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>hentry i j
    _=((∑ i:I,∑ j:I,|A i j| * (z i)^2)+(∑ i:I,∑ j:I,|A i j| * (u j)^2))/2:=by
      simp only [mul_add,div_eq_mul_inv,add_mul,Finset.sum_add_distrib,←Finset.sum_mul]
    _≤_:=by linarith

theorem trace_price {Q C:Matrix I I ℝ} {K D:ℝ} (hQ:RC Q K) (hC:RC C D):
    |Matrix.trace (Q*C)|≤(Fintype.card I:ℝ)*K*D:=by
  have hentry (i j:I):|C j i|≤D:=
    (Finset.single_le_sum (fun k _=>abs_nonneg (C j k)) (Finset.mem_univ i)).trans (hC.row j)
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  calc
    _≤∑ i:I,∑ j:I,|Q i j| * |C j i|:=by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun j:I=>Q i j*C j i) Finset.univ
    _≤∑ i:I,∑ j:I,|Q i j| * D:=
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hentry i j) (abs_nonneg _)
    _≤∑ _i:I,K*D:=by
      simp only [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _=>hQ.row i) hC.nonneg
    _=_:=by simp; ring

theorem actual_qdot_price {Q C':Matrix I I ℝ} {K D:ℝ}
    (hQ:RC Q K) (hC:RC C' D) (z u:I→ℝ):
    |qdot Q (-(Q*C'*Q)) z u|≤K*(energy z+energy u)+K*D*K*energy z:=by
  have hQ':RC (-(Q*C'*Q)) (K*D*K):=rc_neg (rc_mul (rc_mul hQ hC) hQ)
  have he:qdot Q (-(Q*C'*Q)) z u=
      cross Q u z+cross (-(Q*C'*Q)) z z+cross Q z u:=by
    simp only [qdot,cross,Finset.sum_add_distrib]
  rw [he]
  have h1:=cross_price hQ u z
  have h2:=cross_price hQ' z z
  have h3:=cross_price hQ z u
  have ht:|cross Q u z+cross (-(Q*C'*Q)) z z+cross Q z u|≤
      |cross Q u z|+|cross (-(Q*C'*Q)) z z|+|cross Q z u|:=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  nlinarith only [ht,h1,h2,h3]

theorem actual_held_score_price (a:ℂ) {Q C':Matrix I I ℝ} {K D V:ℝ}
    (hQ:RC Q K) (hC:RC C' D) (_hv:0≤V) (z u:I→ℝ)
    (hvel:energy u≤V*(1+energy z)):
    ‖heldScore a Q C' z u‖≤
      ((Fintype.card I:ℝ)*K*D/2+‖a‖*(K*(1+V)+K*D*K))*(1+energy z):=by
  have hz:0≤energy z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have htr:=trace_price hQ hC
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
  have hc:0≤(Fintype.card I:ℝ)*K*D/2:=div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hQ.nonneg) hC.nonneg) (by norm_num)
  nlinarith [mul_nonneg hc hz]

end XuGap.OriginalActualHeldScorePrice432
#print axioms XuGap.OriginalActualHeldScorePrice432.rc_mul
#print axioms XuGap.OriginalActualHeldScorePrice432.rc_neg
#print axioms XuGap.OriginalActualHeldScorePrice432.cross_price
#print axioms XuGap.OriginalActualHeldScorePrice432.trace_price
#print axioms XuGap.OriginalActualHeldScorePrice432.actual_qdot_price
#print axioms XuGap.OriginalActualHeldScorePrice432.actual_held_score_price
