import B7ActualOldOriginalAPWilsonSeamRank432
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators

/-! Exact rank effect of the original same-raw Wilson seam perturbation
on the finite polynomial cutoff. The Horner proof charges just one actual
rank perturbation per degree, not the sum of monomial degrees. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap Polynomial
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem rank_add_bound (A B:Op n):(A+B).rank≤A.rank+B.rank:=by
  rw [Matrix.rank,Matrix.rank,Matrix.rank,Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

def horner (A:Op n)(c:ℕ→ℂ):ℕ→Op n
  | 0=>0
  | k+1=>c 0 • (1:Op n)+A*horner A (fun j=>c (j+1)) k

theorem horner_eq_sum (A:Op n)(c:ℕ→ℂ)(k:ℕ):
    horner A c k=∑j∈Finset.range k,c j • A^j:=by
  induction k generalizing c with
  | zero=>simp [horner]
  | succ k ih =>
    rw [horner,ih,Finset.sum_range_succ']
    simp only [pow_zero,Finset.mul_sum,mul_smul_comm,pow_succ']
    rw [add_comm]

set_option maxHeartbeats 1000000 in
theorem horner_rank_difference (A B:Op n)(c:ℕ→ℂ)(k:ℕ):
    (horner A c (k+1)-horner B c (k+1)).rank≤k*(A-B).rank:=by
  induction k generalizing c with
  | zero=>simp [horner]
  | succ k ih =>
    simp only [horner,add_sub_add_left_eq_sub]
    let X:=horner A (fun j=>c (j+1)) (k+1)
    let Y:=horner B (fun j=>c (j+1)) (k+1)
    have hi:(X-Y).rank≤k*(A-B).rank:=ih (fun j=>c (j+1))
    change (A*X-B*Y).rank≤_
    rw [show A*X-B*Y=(A-B)*X+B*(X-Y) by noncomm_ring]
    calc
      _≤((A-B)*X).rank+(B*(X-Y)).rank:=rank_add_bound _ _
      _≤(A-B).rank+(X-Y).rank:=add_le_add (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
      _≤(A-B).rank+k*(A-B).rank:=Nat.add_le_add_left hi _
      _=_:=by ring

theorem aeval_rank_difference (A B:Op n)(p:ℂ[X]):
    (aeval A p-aeval B p).rank≤p.natDegree*(A-B).rank:=by
  rw [aeval_eq_sum_range,aeval_eq_sum_range,←horner_eq_sum,←horner_eq_sum]
  exact horner_rank_difference A B _ _

def partialPolarityPoly (R:ℕ):ℂ[X]:=
  ∑r∈Finset.range R,C ((1/16:ℂ)*(signCoeff r:ℂ))*polarityTermPoly r

theorem partialPolarityPoly_eval (A:Op n)(R:ℕ):
    aeval A (partialPolarityPoly R)=partialPolarity A R:=by
  simp only [partialPolarityPoly,map_sum,map_mul,aeval_C,polarityTermPoly_eval,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,partialPolarity,
    Finset.mul_sum,mul_smul_comm,smul_smul,mul_assoc]

theorem partialPolarityPoly_degree (R:ℕ):(partialPolarityPoly R).natDegree≤2*R:=by
  unfold partialPolarityPoly
  apply natDegree_sum_le_of_forall_le
  intro r hr
  exact (natDegree_C_mul_le _ _).trans ((polarityTermPoly_degree r).trans (by have :=Finset.mem_range.mp hr;omega))

theorem actual_AP_partialPolarity_rank (U:Config n)(R:ℕ):
    (partialPolarity (wilsonH U) R-partialPolarity (Magnetic.wilsonH U) R).rank≤
      192*R*n^3:=by
  rw [←partialPolarityPoly_eval,←partialPolarityPoly_eval]
  refine (aeval_rank_difference _ _ _).trans ?_
  calc
    _≤(2*R)*(96*n^3):=Nat.mul_le_mul (partialPolarityPoly_degree R) (actual_AP_Wilson_rank_le n U)
    _=_:=by ring

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_partialPolarity_rank
