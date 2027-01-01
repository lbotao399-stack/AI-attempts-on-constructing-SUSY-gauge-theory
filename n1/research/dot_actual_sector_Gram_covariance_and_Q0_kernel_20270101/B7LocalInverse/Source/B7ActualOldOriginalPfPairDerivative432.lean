import B7ActualOldOriginalPfRankTwoSource432
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Actual finite original Pfaffian derivative written in the exact
oriented pair-permutation expansion, with the original factorial/2^r. -/
noncomputable section
set_option maxHeartbeats 60000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2PfaffianCongruence
open scoped Matrix BigOperators
open Equiv Equiv.Perm

def pairAt (r:ℕ)(A:OMat (r*2))(π:Equiv.Perm (Fin (r*2)))(j:Fin r):ℂ:=
  A (π (finProdFinEquiv (j,0))) (π (finProdFinEquiv (j,1)))

def pairDerivativeTerm (r:ℕ)(A B:OMat (r*2))(π:Equiv.Perm (Fin (r*2)))(j:Fin r):ℂ:=
    ((sign π:ℤ):ℂ)*pairAt r B π j*(∏ k∈Finset.univ.erase j,pairAt r A π k)

theorem actual_pf_pair_formula (r:ℕ)(A:OMat (r*2)):
    pfaffianOrdered (r*2) A=((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹*
      ∑π:Equiv.Perm (Fin (r*2)),((sign π:ℤ):ℂ)*∏ j:Fin r,pairAt r A π j:=by
  rw [actual_pf_alternating,pairedAlternating_apply]
  simp only [Pi.basisFun_apply,Matrix.toBilin'_single,pairAt]

theorem actual_pairAt_linear (r:ℕ)(A B:OMat (r*2))(π:Equiv.Perm (Fin (r*2)))(j:Fin r)(t:ℂ):
    pairAt r (A+t • B) π j=pairAt r A π j+t*pairAt r B π j:=by
  simp only [pairAt,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

theorem actual_pf_derivative_pairs (r:ℕ)(A B:OMat (r*2)):
    HasDerivAt (fun t:ℂ=>pfaffianOrdered (r*2) (A+t • B))
      (((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹*∑π:Equiv.Perm (Fin (r*2)),∑ j:Fin r,pairDerivativeTerm r A B π j) 0:=by
  have he:(fun t:ℂ=>pfaffianOrdered (r*2) (A+t • B))=
    (fun t:ℂ=>((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹*
      ∑π:Equiv.Perm (Fin (r*2)),((sign π:ℤ):ℂ)*∏j:Fin r,(pairAt r A π j+t*pairAt r B π j)):=by
    funext t
    rw [actual_pf_pair_formula]
    simp_rw [actual_pairAt_linear]
  rw [he]
  have hp (π:Equiv.Perm (Fin (r*2))):HasDerivAt
      (fun t:ℂ=>∏ j:Fin r,(pairAt r A π j+t*pairAt r B π j))
      (∑j:Fin r,(∏k∈Finset.univ.erase j,pairAt r A π k)*pairAt r B π j) 0:=by
    have hj (j:Fin r):HasDerivAt (fun t:ℂ=>pairAt r A π j+t*pairAt r B π j) (pairAt r B π j) 0:=by
      have hlin:HasDerivAt (fun t:ℂ=>t*pairAt r B π j) (pairAt r B π j) (0:ℂ):=by
        exact hasDerivAt_mul_const (pairAt r B π j)
      exact hlin.const_add (pairAt r A π j)
    simpa only [zero_mul,add_zero,smul_eq_mul] using HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun j _=>hj j)
  have hπ (π:Equiv.Perm (Fin (r*2))):HasDerivAt
      (fun t:ℂ=>((sign π:ℤ):ℂ)*∏j:Fin r,(pairAt r A π j+t*pairAt r B π j))
      (∑j:Fin r,pairDerivativeTerm r A B π j) 0:=by
    have heq:((sign π:ℤ):ℂ)*(∑j:Fin r,(∏k∈Finset.univ.erase j,pairAt r A π k)*pairAt r B π j)=∑j:Fin r,pairDerivativeTerm r A B π j:=by
      unfold pairDerivativeTerm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _;ac_rfl
    rw [←heq]
    exact (hp π).const_mul ((sign π:ℤ):ℂ)
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun π _=>hπ π)).const_mul _
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_pf_derivative_pairs
