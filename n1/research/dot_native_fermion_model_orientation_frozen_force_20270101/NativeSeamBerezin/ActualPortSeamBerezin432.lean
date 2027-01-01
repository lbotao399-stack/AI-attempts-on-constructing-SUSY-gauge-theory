import ActualPortSeamCovariance432
import ActualPortMarkedWholeWord432

/-! AP seam relocation preserves the undivided Berezin measure and
carries each odd marked generator by its exact site sign. Even
bilinears (including their contact) are not modified. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}{n:Type*}[Fintype n][DecidableEq n][Nonempty n]

theorem actualPortSeamUnitaryTranspose432 (d:Site N):
    (actualPortSeamUnitary432 N n d).valᵀ=(actualPortSeamUnitary432 N n d).val := by
  change (jump (Equiv.refl (Site N)) (fun x=>actualPortSeamSiteSign432 d x • (1:Op (SpinIdx×n))))ᵀ=_
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  by_cases h:x=y
  · subst y
    by_cases hst:(s,a)=(t,b)
    · obtain ⟨hs,ha⟩:=Prod.mk.inj hst
      subst t; subst b
      rfl
    · simp [actualPortSeamUnitary432,jump_apply,Matrix.one_apply,hst,Ne.symm hst]
  · simp [actualPortSeamUnitary432,jump_apply,h,Ne.symm h]

theorem actualPortSeamDet432 (d:Site N):
    (actualPortSeamUnitary432 N n d).val.det=1 := by
  change (jump (Equiv.refl (Site N)) (fun x=>actualPortSeamSiteSign432 d x • (1:Op (SpinIdx×n)))).det=1
  rw [YM.CF.Mir.jump_det]
  apply Finset.prod_eq_one
  intro x hx
  rw [Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_prod]
  change actualPortSeamSiteSign432 d x^(4*Fintype.card n)=1
  rw [show 4*Fintype.card n=2*(2*Fintype.card n) by omega,pow_mul,pow_two,
    actualPortSeamSiteSignSquare432,one_pow]

theorem actualPortSeamBerezin432 (d:Site N)[LinearOrder (Tx N n)]
    (O:actualPortGrass432 (Tx N n)):
    actualPortBerezinLight432
      (ExteriorAlgebra.map ((actualPortSeamUnitary432 N n d).valᵀ).toLin' O)=
      actualPortBerezinLight432 O := by
  have h := actualPortBerezinMapApply432
    ((actualPortSeamUnitary432 N n d).valᵀ).toLin' O
  rw [LinearMap.det_toLin',Matrix.det_transpose,actualPortSeamDet432,one_mul] at h
  convert h using 1 <;> try congr 1 <;> try exact Subsingleton.elim _ _

theorem actualPortSeamGenerator432 (d:Site N)[LinearOrder (Tx N n)]
    (x:Site N)(s:SpinIdx)(a:n):
    ExteriorAlgebra.map ((actualPortSeamUnitary432 N n d).valᵀ).toLin'
      (actualPortGrassGen432 (x,s,a)) =
      actualPortSeamSiteSign432 d x • actualPortGrassGen432 (x,s,a) := by
  unfold actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  have hi:((actualPortSeamUnitary432 N n d).valᵀ).toLin' (Pi.single (x,s,a) 1)=
    actualPortSeamSiteSign432 d x • (Pi.single (x,s,a) 1:Tx N n→ℂ) := by
    ext ⟨y,t,b⟩
    rw [Matrix.toLin'_apply,Matrix.mulVec_single_one]
    by_cases h:x=y
    · subst y
      by_cases hs:s=t <;> by_cases ha:a=b <;>
        simp [actualPortSeamUnitary432,jump_apply,Matrix.one_apply,Pi.single_apply,hs,ha,eq_comm]
    · simp [actualPortSeamUnitary432,jump_apply,Pi.single_apply,h,Ne.symm h]
  have h:=congrArg (ExteriorAlgebra.ι ℂ) hi
  simp only [map_smul] at h
  convert h using 1 <;> try congr 1 <;> try rfl <;> try exact Subsingleton.elim _ _
  all_goals
    congr 1
    all_goals first | rfl | (ext i; by_cases he:i=(x,s,a) <;> simp [Pi.single_apply,he])
end
end Paper
#print axioms Paper.actualPortSeamDet432
#print axioms Paper.actualPortSeamBerezin432
#print axioms Paper.actualPortSeamGenerator432
