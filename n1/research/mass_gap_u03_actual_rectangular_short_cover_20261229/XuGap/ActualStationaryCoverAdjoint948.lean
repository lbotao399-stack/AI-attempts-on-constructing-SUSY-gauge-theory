import XuGap.ActualStationaryCoverGenericCharacter948
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Actual cover adjoint changes both endpoint AND displacement.
The literal winding character is conjugated by reversal.
This is exact before shortest representatives or finite cuts. -/
noncomputable section
namespace XuGap.ActualStationaryCoverAdjoint948
open XuGap.ActualStationaryCoverPeriodization948 XuGap.ActualStationaryCoverGenericCharacter948
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L]
 [NormedRing A] [StarRing A] [ContinuousStar A] [NormedAlgebra ℂ A] [StarModule ℂ A] [CompleteSpace A]

def coverAdj (shift:I→L→I) (F:I→L→A) (x:I) (r:L):A:=star (F (shift x r) (-r))

omit [Fintype I] [DecidableEq I] [ContinuousStar A] [NormedAlgebra ℂ A] [StarModule ℂ A] [CompleteSpace A] in
theorem adjoint_twice (shift:I→L→I) (hzero:∀x,shift x 0=x)
    (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (F:I→L→A):coverAdj shift (coverAdj shift F)=F:=by
  funext x r
  simp [coverAdj,hshift,hzero]

omit [Fintype I] [NormedAlgebra ℂ A] [StarModule ℂ A] [CompleteSpace A] in
theorem period_adjoint (shift:I→L→I) (hzero:∀x,shift x 0=x)
    (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (F:I→L→A) (x y:I):
    period shift (coverAdj shift F) x y=star (period shift F y x):=by
  unfold period
  rw [tsum_star]
  rw [←(Equiv.neg L).tsum_eq]
  apply tsum_congr
  intro r
  change (if shift x (-r)=y then star (F (shift x (-r)) (-(-r))) else 0)=
    star (if shift y r=x then F y r else 0)
  have hxy:shift x (-r)=y ↔ shift y r=x:=by
    constructor
    · intro h
      rw [←h,hshift,neg_add_cancel,hzero]
    · intro h
      rw [←h,hshift,add_neg_cancel,hzero]
  by_cases h:shift x (-r)=y
  · rw [if_pos h,if_pos (hxy.mp h),h,neg_neg]
  · rw [if_neg h,if_neg (fun hh=>h (hxy.mpr hh)),star_zero]

omit [Fintype I] [DecidableEq I] [ContinuousStar A] [CompleteSpace A] in
theorem adjoint_phase (shift:I→L→I)
    (φ:I→L→ℂ) (hφ:∀x r,star (φ (shift x r) (-r))=φ x r)
    (F:I→L→A):
    coverAdj shift (actPhase φ F)=actPhase φ (coverAdj shift F):=by
  funext x r
  simp [coverAdj,actPhase,star_smul,hφ]

omit [Fintype I] [CompleteSpace A] in
theorem phase_period_adjoint (shift:I→L→I) (hzero:∀x,shift x 0=x)
    (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (φ:I→L→ℂ) (hφ:∀x r,star (φ (shift x r) (-r))=φ x r)
    (F:I→L→A) (x y:I):
    period shift (actPhase φ (coverAdj shift F)) x y=star (period shift (actPhase φ F) y x):=by
  rw [←adjoint_phase shift φ hφ F,period_adjoint shift hzero hshift]

end XuGap.ActualStationaryCoverAdjoint948
end
#print axioms XuGap.ActualStationaryCoverAdjoint948.adjoint_twice
#print axioms XuGap.ActualStationaryCoverAdjoint948.period_adjoint
#print axioms XuGap.ActualStationaryCoverAdjoint948.adjoint_phase
#print axioms XuGap.ActualStationaryCoverAdjoint948.phase_period_adjoint
