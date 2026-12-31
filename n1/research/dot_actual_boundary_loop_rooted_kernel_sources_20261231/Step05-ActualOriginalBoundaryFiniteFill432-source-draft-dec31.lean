import Step05ActualOriginalBoundaryStereo432
import Step05ActualOriginalBoundaryFiniteCone432
import Step05ActualOriginalBoundaryMissedPoint432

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
  rfl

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
  change |S/d-T/e|≤(90/ε^4)*D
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
          (div_le_div_of_nonneg_left (by positivity) hd (by positivity))
      · have hNum:|T|*|e-d|≤20*D:=by
          have hh:=mul_le_mul hT hED (abs_nonneg _) (by norm_num : (0:ℝ)≤5)
          linarith
        have hDen:(ε^2/2)*(ε^2/2)≤d*e:=mul_le_mul hd he (by positivity) hd0.le
        exact (div_le_div_of_nonneg_right hNum (mul_pos hd0 he0).le).trans
          (div_le_div_of_nonneg_left (by positivity) hDen (by positivity))
    _≤(90/ε^4)*D:=by
      field_simp
      nlinarith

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
    exact hh.trans (by dsimp [L];rw [mul_assoc]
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
    change chord (g x*(g y)⁻¹)≤4*L*d
    nlinarith

#print axioms repairStereoActualCoordinateLipschitz432
#print axioms actualBoundaryFiniteMeshFill432

end
end XuGap.ActualRepairCompactAngle851
