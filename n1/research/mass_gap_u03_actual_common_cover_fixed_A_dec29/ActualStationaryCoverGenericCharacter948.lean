import XuGap.ActualStationaryCoverPeriodization948
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! For the literal winding cocycle, multiplication of the
phase before periodization is exactly multiplicative. This
algebra lemma uses no nearest-displacement choice. -/
noncomputable section
namespace XuGap.ActualStationaryCoverGenericCharacter948
open scoped BigOperators
open XuGap.ActualStationaryCoverPeriodization948
open XuGap.ActualStationaryCoverGenericGroup948
variable {I L A:Type*} [Fintype I] [DecidableEq I] [AddCommGroup L]
  [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def actPhase (φ:I→L→ℂ) (F:I→L→A) (x:I) (r:L):A:=φ x r • F x r

omit [Fintype I] [DecidableEq I] [CompleteSpace A] in
theorem actPhase_prod (shift:I→L→I) (φ:I→L→ℂ)
    (hφ:∀x r s,φ x (r+s)=φ x r*φ (shift x r) s)
    (F G:I→L→A) (x:I) (d:L):
    prodCover shift (actPhase φ F) (actPhase φ G) x d=
      actPhase φ (prodCover shift F G) x d:=by
  unfold prodCover grouped actPhase
  rw [←tsum_const_smul'']
  apply tsum_congr
  intro r
  simp only [Prod.fst,Prod.snd]
  rw [smul_mul_smul_comm,←hφ]
  simp

theorem phase_period_product (shift:I→L→I)
    (hshift:∀x r s,shift (shift x r) s=shift x (r+s))
    (φ:I→L→ℂ) (hφ:∀x r s,φ x (r+s)=φ x r*φ (shift x r) s)
    (hφn:∀x r,‖φ x r‖=1)
    (F G:I→L→A) (hF:∀x,Summable (fun r:L=>‖F x r‖))
    (hG:∀x,Summable (fun r:L=>‖G x r‖)) (x y:I):
    (∑v:I,period shift (actPhase φ F) x v*period shift (actPhase φ G) v y)=
      period shift (actPhase φ (prodCover shift F G)) x y:=by
  have hF' (u:I):Summable (fun r:L=>‖actPhase φ F u r‖):=by
    simpa only [actPhase,norm_smul,hφn,one_mul] using hF u
  have hG' (u:I):Summable (fun r:L=>‖actPhase φ G u r‖):=by
    simpa only [actPhase,norm_smul,hφn,one_mul] using hG u
  rw [period_product shift hshift (actPhase φ F) (actPhase φ G) hF' hG']
  unfold period
  apply tsum_congr
  intro r
  rw [actPhase_prod shift φ hφ F G x r]

end XuGap.ActualStationaryCoverGenericCharacter948
end
#print axioms XuGap.ActualStationaryCoverGenericCharacter948.actPhase_prod
#print axioms XuGap.ActualStationaryCoverGenericCharacter948.phase_period_product
