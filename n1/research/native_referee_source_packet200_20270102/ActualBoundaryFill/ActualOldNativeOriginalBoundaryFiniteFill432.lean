import OriginalActualRepairCompactAngle851
import OriginalActualNativeQuaternionChord851
import OriginalActualRepairPathCompatibility851
import OriginalActualNativeFaceSelectorBall851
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
  rw [repairDotComm432 p w,hw,repairDotComm432 w v]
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

/-! Finite original face-boundary coordinate extension by the same
McShane cone formula, on the literal integer lift. No continuous
choice: compact group fill uses this finite minimum only. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section

def actualBoundaryL1432 (x y:Index):ℝ:=∑j:Fin 4,|((x j-y j:ℤ):ℝ)|

theorem actualBoundaryL1Nonneg432 (x y:Index):0≤actualBoundaryL1432 x y:=by
  unfold actualBoundaryL1432;positivity

theorem actualBoundaryL1Self432 (x:Index):actualBoundaryL1432 x x=0:=by
  simp [actualBoundaryL1432]

theorem actualBoundaryL1Symm432 (x y:Index):
    actualBoundaryL1432 x y=actualBoundaryL1432 y x:=by
  unfold actualBoundaryL1432
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  exact abs_sub_comm _ _

theorem actualBoundaryL1Triangle432 (x y z:Index):
    actualBoundaryL1432 x z≤actualBoundaryL1432 x y+actualBoundaryL1432 y z:=by
  unfold actualBoundaryL1432
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  push_cast
  calc
    |(x j:ℝ)-(z j:ℝ)|=|((x j:ℝ)-(y j:ℝ))+((y j:ℝ)-(z j:ℝ))|:=by ring_nf
    _≤|(x j:ℝ)-(y j:ℝ)|+|(y j:ℝ)-(z j:ℝ)|:=abs_add_le _ _

def actualFiniteConeValues432 (B:Finset Index)(f:Index→ℝ)(L:ℝ)(x:Index):Finset ℝ:=by
  classical
  exact B.image (fun b=>f b+L*actualBoundaryL1432 x b)

def actualFiniteConeExtend432 (B:Finset Index)(hB:B.Nonempty)
    (f:Index→ℝ)(L:ℝ)(x:Index):ℝ:=
  (actualFiniteConeValues432 B f L x).min' (hB.image _)

theorem actualFiniteConeAtBoundary432 (B:Finset Index)(hB:B.Nonempty)
    (f:Index→ℝ)(L:ℝ)
    (h:∀x∈B,∀y∈B,|f x-f y|≤L*actualBoundaryL1432 x y)
    (x:Index)(hx:x∈B):actualFiniteConeExtend432 B hB f L x=f x:=by
  classical
  unfold actualFiniteConeExtend432
  apply le_antisymm
  · have hh:f x∈actualFiniteConeValues432 B f L x:=by
      exact Finset.mem_image.mpr ⟨x,hx,by simp [actualBoundaryL1Self432]⟩
    exact Finset.min'_le _ _ hh
  · obtain ⟨b,hb,he⟩:=Finset.mem_image.mp
      (Finset.min'_mem (actualFiniteConeValues432 B f L x) (hB.image _))
    have hb':f x-f b≤L*actualBoundaryL1432 x b:=(abs_le.mp (h x hx b hb)).2
    rw [←he]
    linarith

theorem actualFiniteConeLipschitz432 (B:Finset Index)(hB:B.Nonempty)
    (f:Index→ℝ)(L:ℝ)(hL:0≤L)(x y:Index):
    |actualFiniteConeExtend432 B hB f L x-actualFiniteConeExtend432 B hB f L y|≤
      L*actualBoundaryL1432 x y:=by
  classical
  have oneSide:∀u v:Index,actualFiniteConeExtend432 B hB f L u-
      actualFiniteConeExtend432 B hB f L v≤L*actualBoundaryL1432 u v:=by
    intro u v
    unfold actualFiniteConeExtend432
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp
      (Finset.min'_mem (actualFiniteConeValues432 B f L v) (hB.image _))
    have hCandidate:f b+L*actualBoundaryL1432 u b∈actualFiniteConeValues432 B f L u:=
      Finset.mem_image.mpr ⟨b,hb,rfl⟩
    have hMin:=Finset.min'_le _ _ hCandidate
    have hTri:=mul_le_mul_of_nonneg_left (actualBoundaryL1Triangle432 u v b) hL
    rw [←he]
    linarith
  refine abs_le.mpr ⟨?_,oneSide x y⟩
  have h:=oneSide y x
  rw [actualBoundaryL1Symm432 y x] at h
  linarith

#print axioms actualFiniteConeAtBoundary432
#print axioms actualFiniteConeLipschitz432
end
end XuGap.ActualRepairInstructionOrbit851

/-! Exact finite SU2 missed-point pigeonhole for original boundary
ratio cover. Concrete S3 candidate patch of (M+1)^3 unit quaternions,
not arbitrary assumed holes. Boundary bins and source Lipschitz
bound remain literal rectangular-mesh supply. -/
namespace XuGap.ActualRepairCompactAngle851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeQuaternionChord851 ActualNativeCurvatureChord851 ActualRepairPathCompatibility851
open scoped BigOperators
noncomputable section

def actualMissedPointCoord432 (M:ℕ)(i:Fin (M+1)):ℝ:=
  ((i.val:ℝ)/(M:ℝ)-1/2)/4

theorem actualMissedPointCoordBound432 (M:ℕ)(hM:0<M)(i:Fin (M+1)):
    |actualMissedPointCoord432 M i|≤1/8:=by
  have hM':(0:ℝ)<M:=by exact_mod_cast hM
  have hi:(i.val:ℝ)≤(M:ℝ):=by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have h0:0≤(i.val:ℝ)/(M:ℝ):=by positivity
  have h1:(i.val:ℝ)/(M:ℝ)≤1:=(div_le_one hM').mpr hi
  unfold actualMissedPointCoord432
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def actualMissedPointQuat432 (M:ℕ)(hM:0<M)(i:Fin 3→Fin (M+1)):SU2:=by
  let b:=actualMissedPointCoord432 M (i 0)
  let c:=actualMissedPointCoord432 M (i 1)
  let d:=actualMissedPointCoord432 M (i 2)
  have hb:=abs_le.mp (actualMissedPointCoordBound432 M hM (i 0))
  have hc:=abs_le.mp (actualMissedPointCoordBound432 M hM (i 1))
  have hd:=abs_le.mp (actualMissedPointCoordBound432 M hM (i 2))
  change -(1/8:ℝ)≤b ∧ b≤1/8 at hb
  change -(1/8:ℝ)≤c ∧ c≤1/8 at hc
  change -(1/8:ℝ)≤d ∧ d≤1/8 at hd
  have h0:0≤1-b^2-c^2-d^2:=by
    nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d,
      mul_nonneg (by linarith [hb.1]:0≤b+1/8) (by linarith [hb.2]:0≤1/8-b),
      mul_nonneg (by linarith [hc.1]:0≤c+1/8) (by linarith [hc.2]:0≤1/8-c),
      mul_nonneg (by linarith [hd.1]:0≤d+1/8) (by linarith [hd.2]:0≤1/8-d)]
  exact unitQuat (Real.sqrt (1-b^2-c^2-d^2)) b c d (by
    rw [Real.sq_sqrt h0];ring)

theorem actualMissedPointQuatLower432 (M:ℕ)(hM:0<M)(i:Fin 3→Fin (M+1))(j:Fin 3):
    qvec (actualMissedPointQuat432 M hM i) j.succ=actualMissedPointCoord432 M (i j):=by
  unfold actualMissedPointQuat432
  fin_cases j <;> simp [qvec,unitQuat_fund,quat,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

theorem actualQvecCoordLeNorm432 (u v:SU2)(j:Fin 4):
    |qvec u j-qvec v j|≤‖qvec u-qvec v‖:=by
  have hn:‖qvec u-qvec v‖^2=∑k:Fin 4,(qvec u k-qvec v k)^2:=by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hsum:(qvec u j-qvec v j)^2≤∑k:Fin 4,(qvec u k-qvec v k)^2:=
    Finset.single_le_sum (f:=fun k:Fin 4=>(qvec u k-qvec v k)^2) (fun k _=>sq_nonneg _) (Finset.mem_univ j)
  rw [←hn] at hsum
  have hsq:|qvec u j-qvec v j|^2=(qvec u j-qvec v j)^2:=sq_abs _
  nlinarith [abs_nonneg (qvec u j-qvec v j),norm_nonneg (qvec u-qvec v),hsq]

theorem actualMissedPointSeparated432 (M:ℕ)(hM:0<M)
    (i i':Fin 3→Fin (M+1))(hne:i≠i'):
    (1:ℝ)/(4*M)≤chord (actualMissedPointQuat432 M hM i*
      (actualMissedPointQuat432 M hM i')⁻¹):=by
  classical
  have hj:∃j,i j≠i' j:=by
    by_contra h
    push_neg at h
    exact hne (funext h)
  obtain ⟨j,hj⟩:=hj
  have hVal:(i j).val≠(i' j).val:=fun he=>hj (Fin.ext he)
  have hGap:1≤|((i j).val:ℤ)-((i' j).val:ℤ)|:=by
    by_cases h:(i j).val<(i' j).val
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have hGapR:(1:ℝ)≤|((i j).val:ℝ)-((i' j).val:ℝ)|:=by exact_mod_cast hGap
  have hM':(0:ℝ)<M:=by exact_mod_cast hM
  have hCoord: (1:ℝ)/(4*M)≤
      |actualMissedPointCoord432 M (i j)-actualMissedPointCoord432 M (i' j)|:=by
    unfold actualMissedPointCoord432
    have he:(((i j).val:ℝ)/(M:ℝ)-1/2)/4-
      (((i' j).val:ℝ)/(M:ℝ)-1/2)/4=
      (((i j).val:ℝ)-((i' j).val:ℝ))/(4*M):=by field_simp <;> ring
    rw [he,abs_div,abs_of_pos (show (0:ℝ)<4*M by positivity)]
    exact div_le_div_of_nonneg_right hGapR (by positivity)
  have hh:=actualQvecCoordLeNorm432 (actualMissedPointQuat432 M hM i)
    (actualMissedPointQuat432 M hM i') j.succ
  rw [actualMissedPointQuatLower432,actualMissedPointQuatLower432,relativeChordEuclidean] at hh
  exact hCoord.trans hh

/-- Finite original boundary cover receiver: each occupied actual
bin has a representative; if every quaternion candidate were within
epsilon of a mesh ratio, choose the corresponding bin. Two
candidates in one bin would violate literal separated patch.
No heat/audio/etc., only SU2 actual chord. -/
theorem actualBoundaryMissedPoint432 {B C:Type} [Fintype C]
    (mesh:Finset B)(ratio:B→SU2)(bin:B→C)(M:ℕ)(hM:0<M)
    (hCount:Fintype.card C<(M+1)^3)
    (hBin:∀x∈mesh,∀y∈mesh,bin x=bin y→
      chord (ratio x*(ratio y)⁻¹)≤(1:ℝ)/(64*M)):
    ∃p:SU2,∀x∈mesh,(1:ℝ)/(16*M)≤chord (p*(ratio x)⁻¹):=by
  classical
  by_contra! h
  let p:=actualMissedPointQuat432 M hM
  have hBad:∀i:Fin 3→Fin (M+1),∃x∈mesh,
      chord (p i*(ratio x)⁻¹)<(1:ℝ)/(16*M):=
    fun i=>h (p i)
  choose x hx hClose using hBad
  have hinj:Function.Injective (fun i=>bin (x i)):=by
    intro i j hij
    by_contra hne
    have hSep:=actualMissedPointSeparated432 M hM i j hne
    have hMid:=hBin (x i) (hx i) (x j) (hx j) hij
    have h3:chord (ratio (x j)*(p j)⁻¹)=chord (p j*(ratio (x j))⁻¹):=by
      rw [←chordInv (p j*(ratio (x j))⁻¹)]
      group
    have he:p i*(p j)⁻¹=
      (p i*(ratio (x i))⁻¹)*(ratio (x i)*(ratio (x j))⁻¹)*
      (ratio (x j)*(p j)⁻¹):=by group
    rw [he] at hSep
    have hmul:=nativeChordMul
      ((p i*(ratio (x i))⁻¹)*(ratio (x i)*(ratio (x j))⁻¹))
      (ratio (x j)*(p j)⁻¹)
    have hmul':=nativeChordMul (p i*(ratio (x i))⁻¹) (ratio (x i)*(ratio (x j))⁻¹)
    have hM':(0:ℝ)<M:=by exact_mod_cast hM
    rw [h3] at hmul
    have hFrac:(1:ℝ)/(4*M)=4*((1:ℝ)/(16*M)):=by field_simp <;> ring
    have hFrac':(1:ℝ)/(64*M)<1/(16*M):=by
      exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith [hM'] : (16:ℝ)*M<64*M)
    change (1:ℝ)/(4*M)≤chord _ at hSep
    rw [hFrac] at hSep
    have hPos:(0:ℝ)<1/(16*M):=by positivity
    linarith only [hSep,hmul,hmul',hClose i,hClose j,hMid,hFrac',hPos]
  have hcard:=Fintype.card_le_of_injective (fun i=>bin (x i)) hinj
  have hh:(M+1)^3≤Fintype.card C:=by simpa [Fintype.card_pi] using hcard
  omega

#print axioms actualMissedPointSeparated432
#print axioms actualBoundaryMissedPoint432
end
end XuGap.ActualRepairCompactAngle851

/-! Original SU2 finite mesh ratio extension from literal boundary
ratio and actual missed pole. Input boundary B is the true integer
face boundary; no general topological extension axiom. This source
uses finite coordinate cone, orthogonal projection, and exact
stereographic inverse. The analytic producer of the literal
boundary bin/ratio Lipschitz hypotheses is separate. -/
namespace XuGap.ActualRepairCompactAngle851
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
 ActualNativeCurvatureChord851 ActualNativeQuaternionChord851
 ActualRepairInstructionOrbit851 ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section

def actualRepairQ432 (u:SU2):RepairQ432:=fun j=>qvec u j

theorem actualRepairQSelf432 (u:SU2):repairDot432 (actualRepairQ432 u) (actualRepairQ432 u)=1:=by
  unfold repairDot432 actualRepairQ432
  rw [Fin.sum_univ_four]
  simp [qvec]
  nlinarith [physicalUnitNorm u]

theorem actualRepairQDistance432 (u v:SU2):
    repairDot432 (actualRepairQ432 u-actualRepairQ432 v) (actualRepairQ432 u-actualRepairQ432 v)=
      chord (u*v⁻¹)^2:=by
  rw [←relativeChordEuclidean]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [repairDot432,actualRepairQ432,pow_two]

theorem actualRepairQAsSU2_432 (u:RepairQ432)(h:repairDot432 u u=1):
    actualRepairQ432 (repairQAsSU2432 u h)=u:=by
  funext j
  unfold actualRepairQ432 repairQAsSU2432
  fin_cases j <;> simp [qvec,unitQuat_fund,quat,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

theorem actualRepairQInjective432:Function.Injective actualRepairQ432:=by
  intro u v h
  have hMat:fundamental u=fundamental v:=by
    have h0:=congrFun h 0
    have h1:=congrFun h 1
    have h2:=congrFun h 2
    have h3:=congrFun h 3
    have e0:fundamental u 0 0=fundamental v 0 0:=by
      apply Complex.ext
      · simpa [actualRepairQ432,qvec] using h0
      · simpa [actualRepairQ432,qvec] using h1
    have e1:fundamental u 0 1=fundamental v 0 1:=by
      apply Complex.ext
      · simpa [actualRepairQ432,qvec] using h2
      · simpa [actualRepairQ432,qvec] using h3
    rw [fundamental_form u,fundamental_form v,e0,e1]
  apply Subtype.ext
  apply Subtype.ext
  exact hMat

theorem repairQCoordinateBound432 (u:RepairQ432)(hu:repairDot432 u u=1)(j:Fin 4):
    |u j|≤1:=by
  have hLe:(u j)^2≤repairDot432 u u:=by
    unfold repairDot432
    simpa [pow_two] using
      (Finset.single_le_sum (fun k _=>mul_self_nonneg (u k)) (Finset.mem_univ j))
  rw [hu] at hLe
  nlinarith [sq_abs (u j),abs_nonneg (u j)]

theorem repairStereoActualPoleGap432 (p u:SU2)(ε:ℝ)(hε:0<ε)
    (h:ε≤chord (u*p⁻¹)):
    ε^2/2≤1-repairDot432 (actualRepairQ432 u) (actualRepairQ432 p):=by
  have hsq:=actualRepairQDistance432 u p
  rw [repairStereoGapSquared432 _ _ (actualRepairQSelf432 p) (actualRepairQSelf432 u)] at hsq
  nlinarith [sq_nonneg ε,Real.sqrt_nonneg (2-traceReal (fundamental (u*p⁻¹)))]

/-- Per-coordinate stereographic Lipschitz estimate with a
conservative 90 epsilon^-4 factor. Finite four coordinates,
pole ε gap, actual chord. No Cauchy Schwarz machinery required. -/
theorem repairStereoActualCoordinateLipschitz432 (p u v:SU2)(ε:ℝ)
    (hε:0<ε)(hε1:ε≤1)
    (hu:ε≤chord (u*p⁻¹))(hv:ε≤chord (v*p⁻¹))(j:Fin 4):
    |repairStereo432 (actualRepairQ432 p) (actualRepairQ432 u) j-
      repairStereo432 (actualRepairQ432 p) (actualRepairQ432 v) j|≤
      (90/ε^4)*chord (u*v⁻¹):=by
  let P:=actualRepairQ432 p
  let U:=actualRepairQ432 u
  let V:=actualRepairQ432 v
  let a:=repairDot432 U P
  let b:=repairDot432 V P
  let d:=1-a
  let e:=1-b
  let D:=chord (u*v⁻¹)
  have hD:0≤D:=Real.sqrt_nonneg _
  have hd:ε^2/2≤d:=repairStereoActualPoleGap432 p u ε hε hu
  have he:ε^2/2≤e:=repairStereoActualPoleGap432 p v ε hε hv
  have hd0:0<d:=by nlinarith
  have he0:0<e:=by nlinarith
  have hc:∀k,|U k-V k|≤D:=by
    intro k
    change |qvec u k-qvec v k|≤chord (u*v⁻¹)
    rw [←relativeChordEuclidean]
    exact actualQvecCoordLeNorm432 u v k
  have hp:∀k,|P k|≤1:=repairQCoordinateBound432 P (actualRepairQSelf432 p)
  have hUc:∀k,|U k|≤1:=repairQCoordinateBound432 U (actualRepairQSelf432 u)
  have hVc:∀k,|V k|≤1:=repairQCoordinateBound432 V (actualRepairQSelf432 v)
  have hab:|a-b|≤4*D:=by
    have heq:a-b=∑k:Fin 4,(U k-V k)*P k:=by
      unfold a b repairDot432
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _;ring
    rw [heq]
    calc
      |∑k:Fin 4,(U k-V k)*P k|≤∑k:Fin 4,|(U k-V k)*P k|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_k:Fin 4,D:=Finset.sum_le_sum (fun k _=>by
        rw [abs_mul]
        exact (mul_le_mul (hc k) (hp k) (abs_nonneg _) hD).trans_eq (mul_one _))
      _=4*D:=by simp
  have hb:|b|≤4:=by
    unfold b repairDot432
    calc
      |∑k:Fin 4,V k*P k|≤∑k:Fin 4,|V k*P k|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑_k:Fin 4,(1:ℝ):=Finset.sum_le_sum (fun k _=>by
        rw [abs_mul]
        exact (mul_le_mul (hVc k) (hp k) (abs_nonneg _) zero_le_one).trans_eq (mul_one _))
      _=4:=by norm_num
  let S:=U j-a*P j
  let T:=V j-b*P j
  have hST:|S-T|≤5*D:=by
    have hEq:S-T=(U j-V j)-(a-b)*P j:=by dsimp [S,T];ring
    rw [hEq]
    calc
      |(U j-V j)-(a-b)*P j|≤|U j-V j|+|(a-b)*P j|:=abs_sub _ _
      _≤D+4*D:=add_le_add (hc j) (by
        rw [abs_mul]
        exact (mul_le_mul hab (hp j) (abs_nonneg _) (by positivity)).trans_eq (mul_one _))
      _=5*D:=by ring
  have hT:|T|≤5:=by
    dsimp [T]
    calc
      |V j-b*P j|≤|V j|+|b*P j|:=abs_sub _ _
      _≤1+4:=add_le_add (hVc j) (by
        rw [abs_mul]
        exact (mul_le_mul hb (hp j) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _))
      _=5:=by norm_num
  have hED:|e-d|≤4*D:=by
    have heq:e-d=a-b:=by dsimp [d,e];ring
    rwa [heq]
  unfold repairStereo432 repairOrthoProject432
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  have hForm : (1/d)*S-(1/e)*T=S/d-T/e:=by ring
  change |(1/d)*S-(1/e)*T|≤(90/ε^4)*D
  rw [hForm]
  have hEq:S/d-T/e=(S-T)/d+T*(e-d)/(d*e):=by
    field_simp
    <;> ring
  rw [hEq]
  calc
    |(S-T)/d+T*(e-d)/(d*e)|≤|(S-T)/d|+|T*(e-d)/(d*e)|:=abs_add_le _ _
    _≤(5*D)/(ε^2/2)+(20*D)/((ε^2/2)*(ε^2/2)):=by
      rw [abs_div,abs_div,abs_of_pos hd0,abs_of_pos (mul_pos hd0 he0),abs_mul]
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hST hd0.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hd)
      · have hNum:|T| * |e-d|≤20*D:=by
          have hh:=mul_le_mul hT hED (abs_nonneg _) (by norm_num : (0:ℝ)≤5)
          linarith
        have hDen:(ε^2/2)*(ε^2/2)≤d*e:=mul_le_mul hd he (by positivity) hd0.le
        exact (div_le_div_of_nonneg_right hNum (mul_pos hd0 he0).le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hDen)
    _≤(90/ε^4)*D:=by
      have hSq:ε^2≤1:=by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε1)]
      have hProd:D*ε^2≤D*1:=mul_le_mul_of_nonneg_left hSq hD
      field_simp
      nlinarith only [hProd]

theorem repairOrthoProjectSub432 (p u v:RepairQ432):
    repairOrthoProject432 p (u-v)=repairOrthoProject432 p u-repairOrthoProject432 p v:=by
  unfold repairOrthoProject432
  rw [repairDotSubLeft432,sub_smul]
  abel

/-- Fully finite original ratio mesh extension once the true missed
pole and boundary Lipschitz estimates have been supplied. All
coordinates use the original integer lift and actual SU2. This
theorem yields actual boundary equality and a uniform per-edge
bound on every genuine elementary stored edge. -/
theorem actualBoundaryFiniteMeshFill432 (B:Finset Index)(hB:B.Nonempty)
    (ratio:Index→SU2)(p:SU2)(ε A:ℝ)(hε:0<ε)(hε1:ε≤1)(hA:0≤A)
    (hHole:∀x∈B,ε≤chord (ratio x*p⁻¹))
    (hLip:∀x∈B,∀y∈B,chord (ratio x*(ratio y)⁻¹)≤A*actualBoundaryL1432 x y):
    ∃g:Index→SU2,(∀x∈B,g x=ratio x)∧
      ∀x y,chord (g x*(g y)⁻¹)≤(4*(90/ε^4)*A)*actualBoundaryL1432 x y:=by
  classical
  let P:=actualRepairQ432 p
  let L:ℝ:=(90/ε^4)*A
  have hL:0≤L:=by dsimp [L];positivity
  let f:Fin 4→Index→ℝ:=fun j x=>repairStereo432 P (actualRepairQ432 (ratio x)) j
  have hf:∀j,∀x∈B,∀y∈B,|f j x-f j y|≤L*actualBoundaryL1432 x y:=by
    intro j x hx y hy
    have hh:=repairStereoActualCoordinateLipschitz432 p (ratio x) (ratio y) ε hε hε1
      (hHole x hx) (hHole y hy) j
    exact hh.trans (by
      dsimp [L]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLip x hx y hy) (by positivity))
  let ext:Index→RepairQ432:=fun x j=>actualFiniteConeExtend432 B hB (f j) L x
  let w:Index→RepairQ432:=fun x=>repairOrthoProject432 P (ext x)
  let out:Index→RepairQ432:=fun x=>repairStereoInverse432 P (w x)
  have hP:repairDot432 P P=1:=actualRepairQSelf432 p
  have hw:∀x,repairDot432 (w x) P=0:=fun x=>repairOrthoProjectPerp432 P (ext x) hP
  have hout:∀x,repairDot432 (out x) (out x)=1:=
    fun x=>repairStereoInverseUnit432 P (w x) hP (hw x)
  let g:Index→SU2:=fun x=>repairQAsSU2432 (out x) (hout x)
  have hgQ:∀x,actualRepairQ432 (g x)=out x:=fun x=>actualRepairQAsSU2_432 (out x) (hout x)
  refine ⟨g,?_,?_⟩
  · intro x hx
    apply actualRepairQInjective432
    rw [hgQ]
    have hExt:ext x=repairStereo432 P (actualRepairQ432 (ratio x)):=by
      funext j
      exact actualFiniteConeAtBoundary432 B hB (f j) L (hf j) x hx
    have hW:w x=repairStereo432 P (actualRepairQ432 (ratio x)):=by
      unfold w
      rw [hExt,repairOrthoProjectSelf432]
      exact repairStereoPerp432 P _ hP
    have hgap:1-repairDot432 (actualRepairQ432 (ratio x)) P>0:=by
      have hh:=repairStereoActualPoleGap432 p (ratio x) ε hε (hHole x hx)
      nlinarith
    unfold out
    rw [hW,repairStereoRightInverse432 P _ hP (actualRepairQSelf432 (ratio x)) hgap]
  · intro x y
    let d:=actualBoundaryL1432 x y
    have hd:0≤d:=actualBoundaryL1Nonneg432 x y
    have hCoord:∀j,|ext x j-ext y j|≤L*d:=
      fun j=>actualFiniteConeLipschitz432 B hB (f j) L hL x y
    have hExt:repairDot432 (ext x-ext y) (ext x-ext y)≤4*(L*d)^2:=by
      unfold repairDot432
      calc
        _≤∑j:Fin 4,(L*d)^2:=Finset.sum_le_sum (fun j _=>by
          have hh:=hCoord j
          have h0:0≤L*d:=mul_nonneg hL hd
          change (ext x j-ext y j)*(ext x j-ext y j)≤(L*d)^2
          nlinarith [sq_abs (ext x j-ext y j),abs_nonneg (ext x j-ext y j)])
        _=4*(L*d)^2:=by simp
    have hW:repairDot432 (w x-w y) (w x-w y)≤4*(L*d)^2:=by
      unfold w
      rw [←repairOrthoProjectSub432]
      exact (repairOrthoProjectContractSq432 P (ext x-ext y) hP).trans hExt
    have hO:repairDot432 (out x-out y) (out x-out y)≤16*(L*d)^2:=by
      have hh:=repairStereoInverseTwoLipschitzSq432 P (w x) (w y) hP (hw x) (hw y)
      exact hh.trans (by nlinarith)
    have hS:=actualRepairQDistance432 (g x) (g y)
    rw [hgQ,hgQ] at hS
    have hChord:(chord (g x*(g y)⁻¹))^2≤16*(L*d)^2:=hS.symm.trans_le hO
    have hChord0:0≤chord (g x*(g y)⁻¹):=Real.sqrt_nonneg _
    have hBound:0≤4*L*d:=by positivity
    have hGoal:chord (g x*(g y)⁻¹)≤4*L*d:=by nlinarith
    simpa [L,d,mul_assoc] using hGoal

#print axioms repairStereoActualCoordinateLipschitz432
#print axioms actualBoundaryFiniteMeshFill432

end
end XuGap.ActualRepairCompactAngle851
