import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Exact original old matrix polarity conjugation via finite-dimensional
linear equivalence and totalized tsum. No inverse of the Wilson matrix,
spectral approximation, or changed physical law. -/
noncomputable section
namespace B7ActualOldPhysicalConjugation
open XuGap.ActualFiniteSU2OverlapU01
open scoped Matrix
variable (n:ℕ)

def gaugeConj (G H:Op n)(hGH:G*H=1)(hHG:H*G=1):Op n≃ₗ[ℂ] Op n where
  toFun A:=G*A*H
  invFun A:=H*A*G
  left_inv A:=by
    calc H*(G*A*H)*G=(H*G)*A*(H*G):=by noncomm_ring
         _=A:=by simp [hHG]
  right_inv A:=by
    calc G*(H*A*G)*H=(G*H)*A*(G*H):=by noncomm_ring
         _=A:=by simp [hGH]
  map_add' A B:=by noncomm_ring
  map_smul' c A:=by simp [mul_smul_comm,smul_mul_assoc]

theorem gaugeConj_apply (G H:Op n)(hGH:G*H=1)(hHG:H*G=1)(A:Op n):
    gaugeConj n G H hGH hHG A=G*A*H:=rfl

theorem gaugeConj_one (G H:Op n)(hGH:G*H=1)(hHG:H*G=1):
    gaugeConj n G H hGH hHG 1=1:=by simp [gaugeConj_apply,hGH]

theorem gaugeConj_mul (G H:Op n)(hGH:G*H=1)(hHG:H*G=1)(A B:Op n):
    gaugeConj n G H hGH hHG (A*B)=
      gaugeConj n G H hGH hHG A*gaugeConj n G H hGH hHG B:=by
  simp only [gaugeConj_apply]
  calc
    G*(A*B)*H=G*A*(H*G)*B*H:=by rw [hHG,mul_one];noncomm_ring
    _=(G*A*H)*(G*B*H):=by noncomm_ring

theorem gaugeConj_pow (G H:Op n)(hGH:G*H=1)(hHG:H*G=1)(A:Op n)(k:ℕ):
    gaugeConj n G H hGH hHG (A^k)=(gaugeConj n G H hGH hHG A)^k:=by
  induction k with
  | zero=>simp [gaugeConj_one]
  | succ k ih=>simp [pow_succ,gaugeConj_mul,ih]

theorem gaugeConj_slack (G H:Op n)(hGH:G*H=1)(hHG:H*G=1)(A:Op n):
    gaugeConj n G H hGH hHG (slack A)=slack (gaugeConj n G H hGH hHG A):=by
  simp [slack,gaugeConj_one,gaugeConj_pow]

theorem gaugeConj_polarity (G H:Op n)(hGH:G*H=1)(hHG:H*G=1)(A:Op n):
    gaugeConj n G H hGH hHG (polarity A)=polarity (gaugeConj n G H hGH hHG A):=by
  let e:=gaugeConj n G H hGH hHG
  have ht:e (∑'k:ℕ,(signCoeff k:ℂ) • (slack A)^k)=
      ∑'k:ℕ,(signCoeff k:ℂ) • (slack (e A))^k:=by
    change e.toContinuousLinearEquiv (∑'k:ℕ,(signCoeff k:ℂ) • (slack A)^k)=_
    rw [ContinuousLinearEquiv.map_tsum]
    change (∑'k:ℕ,e ((signCoeff k:ℂ) • (slack A)^k))=_
    simp only [map_smul]
    simp_rw [show ∀k:ℕ,e ((slack A)^k)=(slack (e A))^k by
      intro k;exact (gaugeConj_pow n G H hGH hHG (slack A) k).trans (by rw [gaugeConj_slack])]
  change e (polarity A)=polarity (e A)
  unfold polarity
  rw [show ∀B C:Op n,e (B*C)=e B*e C by intro B C;exact gaugeConj_mul n G H hGH hHG B C]
  rw [map_smul,ht]

theorem gaugeConj_star (G H:Op n)(hGH:G*H=1)(hHG:H*G=1)
    (hstar:H=star G)(A:Op n):
    gaugeConj n G H hGH hHG (star A)=star (gaugeConj n G H hGH hHG A):=by
  simp [gaugeConj_apply,star_mul,hstar,mul_assoc]

end B7ActualOldPhysicalConjugation
#print axioms B7ActualOldPhysicalConjugation.gaugeConj_polarity
