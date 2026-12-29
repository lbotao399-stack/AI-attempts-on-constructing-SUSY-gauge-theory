import XuGap.ActualStationaryCoverPeriodization948
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! Actual color deck rotations act on intermediate coefficient
by conjugation, not by commuting a curved matrix through a seam.
The terminal unitary remains on the right of the cover entry. -/
noncomputable section
namespace XuGap.ActualStationaryCovariantCoverAlgebra948
open scoped BigOperators
open XuGap.ActualStationaryCoverGenericGroup948
open XuGap.ActualStationaryCoverPeriodization948
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L]
  [NormedRing A] [CompleteSpace A]

def covProd (shift:I→L→I) (J:I→L→Aˣ)
    (F G:I→L→A) (x:I) (d:L):A:=
  grouped (fun p:L×L=>F x p.1*
    ((J x p.1:A)*G (shift x p.1) p.2*(↑((J x p.1)⁻¹):A))) d

def seamPush (J:I→L→Aˣ) (F:I→L→A) (x:I) (r:L):A:=F x r*(J x r:A)

omit [Fintype I] [DecidableEq I] [CompleteSpace A] in
theorem cov_prod_exact (shift:I→L→I) (J:I→L→Aˣ)
    (hJ:∀x r s,J x (r+s)=J x r*J (shift x r) s)
    (F G:I→L→A) (x:I) (d:L)
    (hs:Summable (fun r:L=>F x r*
      ((J x r:A)*G (shift x r) (d-r)*(↑((J x r)⁻¹):A)))) :
    prodCover shift (seamPush J F) (seamPush J G) x d=
      seamPush J (covProd shift J F G) x d:=by
  unfold prodCover covProd seamPush grouped
  rw [←hs.tsum_mul_right]
  apply tsum_congr
  intro r
  simp only [Prod.fst,Prod.snd]
  have hj:J x d=J x r*J (shift x r) (d-r):=by
    rw [←hJ,show r+(d-r)=d by abel]
  rw [hj,Units.val_mul]
  calc
    _=F x r*((J x r:A)*G (shift x r) (d-r))*
      (J (shift x r) (d-r):A):=by noncomm_ring
    _=_:=by
      simp only [mul_assoc,Units.inv_mul_cancel_left]

end XuGap.ActualStationaryCovariantCoverAlgebra948
end
#print axioms XuGap.ActualStationaryCovariantCoverAlgebra948.cov_prod_exact
