import ActualPortNativePiTurnMirrorFactor432
import ActualPortTargetMirrorInvolution432
import ActualPortNativeProperMirrorSpinRelation432
/-! Exact anti-intertwining of the literal proper time-plane pi turn
and the target mirror on one physical Grassmann generator. The odd
sign is an actual spin/seam sign, not an independent source phase. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.Scroll YM.CF.Fock YM.Lattice Matrix Finset
open scoped Classical BigOperators ComplexConjugate Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 1200000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]

def actualPortNativePiTurnGrass432(d:Site N) :=
  ExteriorAlgebra.map (actualPortNativeShapeRealCut432 N
    (actualPortNativeMirrorTurn432 (0:Cover))
    (actualPortNativePiTurnSpin432 (0:Axis) timeAxis) d).valᵀ.toLin'

theorem actualPortNativePiTurnGenSpin432(d x:Site N)(b:SpinIdx)(c:Fin 3):
    actualPortNativePiTurnGrass432 d (actualPortGrassGen432 (x,b,c))=
    ∑j:SpinIdx,(actualPortShapeLocalFactor432 (actualPortNativeMirrorTurn432 (0:Cover)) d x *
      (actualPortNativePiTurnSpin432 (0:Axis) timeAxis).val b j) •
      actualPortGrassGen432 ((actualPortNativeMirrorTurn432 (0:Cover)).mills N x,j,c):=by
  unfold actualPortNativePiTurnGrass432
  have hG:=actualPortShapeLocalGenerator432 (actualPortNativeMirrorTurn432 (0:Cover))
    (actualPortNativePiTurnSpin432 (0:Axis) timeAxis) d x (b,c)
  rw [hG]
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single c]
  · simp [actualPortShapeLocalMatrix432,Matrix.smul_apply,Matrix.kronecker_apply]
  · intro k hk hne
    simp [actualPortShapeLocalMatrix432,Matrix.smul_apply,Matrix.kronecker_apply,Ne.symm hne]
  · simp

theorem actualPortNativePiTurnMirrorGenAnti432
    {θ:actualPortGrass432 (Tx N (Fin 3))→actualPortGrass432 (Tx N (Fin 3))}
    (h:actualPortTargetIsMirror432 θ)(d x:Site N)(b:SpinIdx)(c:Fin 3):
    θ (actualPortNativePiTurnGrass432 d (actualPortGrassGen432 (x,b,c)))=
      -(actualPortNativePiTurnGrass432 d (θ (actualPortGrassGen432 (x,b,c)))):=by
  rw [actualPortNativePiTurnGenSpin432,actualPortTargetMirrorSum432 h,h.gluino,map_sum]
  simp only [h.smul,h.gluino,map_smul,actualPortNativePiTurnGenSpin432,Finset.smul_sum,smul_smul]
  let a:=actualPortNativeMirrorTurn432 (0:Cover)
  have hsite:Function.update (a.mills N x) 3 (-1-(a.mills N x) 3)=
      a.mills N (Function.update x 3 (-1-x 3)):=by
    rw [←actualPortTargetMirrorMatter432,←actualPortTargetMirrorMatter432]
    exact (actualPortNativePiTurnMirrorCommute432 x).symm
  have hf:actualPortShapeLocalFactor432 a d (Function.update x 3 (-1-x 3))=
      actualPortShapeLocalFactor432 a d x:=by
    rw [←actualPortTargetMirrorMatter432]
    exact actualPortNativePiTurnMirrorFactor432 d x
  have hreal:star (actualPortShapeLocalFactor432 a d x)=actualPortShapeLocalFactor432 a d x:=by
    unfold actualPortShapeLocalFactor432
    rw [actualPortNativePiTurnPayA432,mul_one,star_mul]
    have hs (y:Site N):star (actualPortSeamSiteSign432 d y)=actualPortSeamSiteSign432 d y:=by
      unfold actualPortSeamSiteSign432
      rw [star_prod]
      apply Finset.prod_congr rfl
      intro i hi
      unfold actualPortSeamSignOne432
      split <;> simp
    rw [hs,hs,mul_comm]
  change _=_
  simp only [show actualPortNativeMirrorTurn432 (0:Cover)=a from rfl,hsite,hf,star_mul,hreal]
  rw [Finset.sum_comm]
  fin_cases b <;> simp [actualPortNativeProperMirrorSpinTable432,actualPortTargetMirrorSpinTable432,
    Fin.sum_univ_four,mul_assoc,←add_smul,←neg_smul] <;> module
end
end Paper
#print axioms Paper.actualPortNativePiTurnGenSpin432
#print axioms Paper.actualPortNativePiTurnMirrorGenAnti432
