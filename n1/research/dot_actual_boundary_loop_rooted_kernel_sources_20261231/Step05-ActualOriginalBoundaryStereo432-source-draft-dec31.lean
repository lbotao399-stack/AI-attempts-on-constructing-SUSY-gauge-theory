import OriginalActualRepairCompactAngle851
import Mathlib.Tactic

/-! Exact quaternion stereographic algebra for original SU2
boundary extension. Finite four-real-coordinate dot product,
orthogonal projection, unit-quaternion inverse and global squared
distance identity. No analytic filling or source score assumed. -/
namespace XuGap.ActualRepairCompactAngle851
open scoped BigOperators
noncomputable section
abbrev RepairQ432:=Fin 4→ℝ

def repairDot432 (u v:RepairQ432):ℝ:=∑j:Fin 4,u j*v j

theorem repairDotComm432 (u v:RepairQ432):repairDot432 u v=repairDot432 v u:=by
  unfold repairDot432
  apply Finset.sum_congr rfl
  intro j _;ring

theorem repairDotAddLeft432 (u v w:RepairQ432):
    repairDot432 (u+v) w=repairDot432 u w+repairDot432 v w:=by
  unfold repairDot432
  simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem repairDotAddRight432 (u v w:RepairQ432):
    repairDot432 u (v+w)=repairDot432 u v+repairDot432 u w:=by
  rw [repairDotComm432 u,repairDotAddLeft432,repairDotComm432 v u,repairDotComm432 w u]

theorem repairDotSubLeft432 (u v w:RepairQ432):
    repairDot432 (u-v) w=repairDot432 u w-repairDot432 v w:=by
  unfold repairDot432
  simp [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem repairDotSubRight432 (u v w:RepairQ432):
    repairDot432 u (v-w)=repairDot432 u v-repairDot432 u w:=by
  rw [repairDotComm432 u,repairDotSubLeft432,repairDotComm432 v u,repairDotComm432 w u]

theorem repairDotSmulLeft432 (a:ℝ)(u v:RepairQ432):
    repairDot432 (a•u) v=a*repairDot432 u v:=by
  unfold repairDot432
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem repairDotSmulRight432 (a:ℝ)(u v:RepairQ432):
    repairDot432 u (a•v)=a*repairDot432 u v:=by
  rw [repairDotComm432 u,repairDotSmulLeft432,repairDotComm432 v u]

theorem repairDotSelfNonneg432 (u:RepairQ432):0≤repairDot432 u u:=by
  unfold repairDot432
  exact Finset.sum_nonneg (fun j _=>mul_self_nonneg _)

def repairOrthoProject432 (p u:RepairQ432):RepairQ432:=
  u-(repairDot432 u p)•p

theorem repairOrthoProjectPerp432 (p u:RepairQ432)(hp:repairDot432 p p=1):
    repairDot432 (repairOrthoProject432 p u) p=0:=by
  simp [repairOrthoProject432,repairDotSubLeft432,repairDotSmulLeft432,hp]

theorem repairOrthoProjectSelf432 (p u:RepairQ432)(h:repairDot432 u p=0):
    repairOrthoProject432 p u=u:=by simp [repairOrthoProject432,h]

theorem repairOrthoProjectContractSq432 (p u:RepairQ432)(hp:repairDot432 p p=1):
    repairDot432 (repairOrthoProject432 p u) (repairOrthoProject432 p u)≤repairDot432 u u:=by
  unfold repairOrthoProject432
  simp only [repairDotSubLeft432,repairDotSubRight432,repairDotSmulLeft432,repairDotSmulRight432,hp]
  rw [repairDotComm432 p u]
  nlinarith [sq_nonneg (repairDot432 u p)]

def repairStereo432 (p u:RepairQ432):RepairQ432:=
  (1/(1-repairDot432 u p))•repairOrthoProject432 p u

def repairStereoInverse432 (p w:RepairQ432):RepairQ432:=
  ((repairDot432 w w-1)/(1+repairDot432 w w))•p+
    (2/(1+repairDot432 w w))•w

theorem repairStereoPerp432 (p u:RepairQ432)(hp:repairDot432 p p=1):
    repairDot432 (repairStereo432 p u) p=0:=by
  simp [repairStereo432,repairDotSmulLeft432,repairOrthoProjectPerp432 p u hp]

theorem repairStereoGapSquared432 (p u:RepairQ432)
    (hp:repairDot432 p p=1)(hu:repairDot432 u u=1):
    repairDot432 (u-p) (u-p)=2*(1-repairDot432 u p):=by
  simp only [repairDotSubLeft432,repairDotSubRight432,hp,hu]
  rw [repairDotComm432 p u]
  ring

theorem repairStereoInverseUnit432 (p w:RepairQ432)
    (hp:repairDot432 p p=1)(hw:repairDot432 w p=0):
    repairDot432 (repairStereoInverse432 p w) (repairStereoInverse432 p w)=1:=by
  unfold repairStereoInverse432
  simp only [repairDotAddLeft432,repairDotAddRight432,repairDotSmulLeft432,repairDotSmulRight432,hp,hw]
  rw [repairDotComm432 p w,hw]
  have hn:1+repairDot432 w w≠0:=by linarith [repairDotSelfNonneg432 w]
  field_simp
  <;> ring

/-- Exact inverse stereographic distance identity; both vectors in
p⊥, denominator >=1. No compactness needed for inverse's Lipschitz. -/
theorem repairStereoInverseDistanceSq432 (p v w:RepairQ432)
    (hp:repairDot432 p p=1)(hv:repairDot432 v p=0)(hw:repairDot432 w p=0):
    repairDot432 (repairStereoInverse432 p v-repairStereoInverse432 p w)
      (repairStereoInverse432 p v-repairStereoInverse432 p w)=
      4*repairDot432 (v-w) (v-w)/((1+repairDot432 v v)*(1+repairDot432 w w)):=by
  have hV:=repairStereoInverseUnit432 p v hp hv
  have hW:=repairStereoInverseUnit432 p w hp hw
  simp only [repairDotSubLeft432,repairDotSubRight432,hV,hW]
  rw [repairDotComm432 (repairStereoInverse432 p w) (repairStereoInverse432 p v)]
  unfold repairStereoInverse432
  simp only [repairDotAddLeft432,repairDotAddRight432,repairDotSmulLeft432,repairDotSmulRight432,hp,hv,hw]
  rw [repairDotComm432 p v,hv,repairDotComm432 p w,hw,repairDotComm432 w v]
  have h1:1+repairDot432 v v≠0:=by linarith [repairDotSelfNonneg432 v]
  have h2:1+repairDot432 w w≠0:=by linarith [repairDotSelfNonneg432 w]
  field_simp
  <;> ring

theorem repairStereoInverseTwoLipschitzSq432 (p v w:RepairQ432)
    (hp:repairDot432 p p=1)(hv:repairDot432 v p=0)(hw:repairDot432 w p=0):
    repairDot432 (repairStereoInverse432 p v-repairStereoInverse432 p w)
      (repairStereoInverse432 p v-repairStereoInverse432 p w)≤
      4*repairDot432 (v-w) (v-w):=by
  rw [repairStereoInverseDistanceSq432 p v w hp hv hw]
  have h1:1≤1+repairDot432 v v:=by linarith [repairDotSelfNonneg432 v]
  have h2:1≤1+repairDot432 w w:=by linarith [repairDotSelfNonneg432 w]
  have hDen:1≤(1+repairDot432 v v)*(1+repairDot432 w w):=by nlinarith
  exact div_le_self (by positivity [repairDotSelfNonneg432 (v-w)]) hDen

/-- Literal right inverse of the projection on the missed-pole
domain. Avoids any topological continuation claim. -/
theorem repairStereoRightInverse432 (p u:RepairQ432)
    (hp:repairDot432 p p=1)(hu:repairDot432 u u=1)
    (hgap:1-repairDot432 u p>0):
    repairStereoInverse432 p (repairStereo432 p u)=u:=by
  let a:=repairDot432 u p
  let w:=repairStereo432 p u
  have hd:1-a≠0:=by exact ne_of_gt hgap
  have hww:repairDot432 w w=(1+a)/(1-a):=by
    unfold w repairStereo432 repairOrthoProject432
    simp only [repairDotSmulLeft432,repairDotSmulRight432,repairDotSubLeft432,
      repairDotSubRight432,hu,hp]
    rw [repairDotComm432 p u]
    change _=(1+a)/(1-a)
    dsimp [a] at hd ⊢
    field_simp
    <;> ring
  have hDen:1+repairDot432 w w≠0:=by linarith [repairDotSelfNonneg432 w]
  change repairStereoInverse432 p w=u
  unfold repairStereoInverse432
  rw [hww]
  have hA:(((1+a)/(1-a)-1)/(1+(1+a)/(1-a)))=a:=by
    field_simp
    <;> ring
  have hB:(2/(1+(1+a)/(1-a)))=1-a:=by
    field_simp
    <;> ring
  rw [hA,hB]
  unfold w repairStereo432 repairOrthoProject432
  change a•p+(1-a)•((1/(1-a))•(u-a•p))=u
  rw [smul_smul]
  have hOne:(1-a)*(1/(1-a))=1:=by field_simp
  rw [hOne,one_smul]
  abel

/-- Literal unit quaternion as actual SU2, not new target sphere.
The four coordinate dot self equals sum square=1. -/
def repairQAsSU2432 (u:RepairQ432)(h:repairDot432 u u=1):ActualFiniteSU2OverlapU01.SU2:=
  unitQuat (u 0) (u 1) (u 2) (u 3) (by
    unfold repairDot432 at h
    rw [Fin.sum_univ_four] at h
    nlinarith)

#print axioms repairOrthoProjectContractSq432
#print axioms repairStereoInverseDistanceSq432
#print axioms repairStereoRightInverse432
end
end XuGap.ActualRepairCompactAngle851
