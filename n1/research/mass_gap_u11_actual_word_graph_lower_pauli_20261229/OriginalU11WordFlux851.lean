import XuGap.OriginalU11GraphWord851
import XuGap.ActualTranslationGeneratorFromDerivative

/-! Reconstructed charges, with the original positive-time word image
and literal Euclidean fluxes, not a Superalgebra premise. Equations are
tested modulo the same word-to-Hilbert quotient before closure. -/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup W] [Module ℂ W] (S : JointSpectrum H)
local notation "D" => S.resolution.smooth

theorem originalRegularZero851 : ActualSeminormRegular S (0:Module.End ℂ D) := by
  intro m
  exact ⟨m,0,le_rfl,fun _=>by simp⟩

theorem originalRegularSub851 {A B:Module.End ℂ D}
    (hA:ActualSeminormRegular S A) (hB:ActualSeminormRegular S B):
    ActualSeminormRegular S (A-B):=by
  have h:=ActualSeminormRegular.add S hA (ActualSeminormRegular.smul S hB (-1:ℂ))
  rw [show (-1:ℂ) • B = -B from neg_one_smul ℂ B] at h
  simpa only [sub_eq_add_neg] using h

theorem originalRegularBispinor851 (P:Fin 4→Module.End ℂ D)
    (hP:∀ j,ActualSeminormRegular S (P j)) (i j:Fin 2):
    ActualSeminormRegular S (bispinor P i j):=by
  unfold bispinor
  split_ifs <;> first
    | exact ActualSeminormRegular.add S (hP _) (hP _)
    | exact originalRegularSub851 S (hP _) (hP _)
    | exact originalRegularSub851 S (hP _) (ActualSeminormRegular.smul S (hP _) _)
    | exact ActualSeminormRegular.add S (hP _) (ActualSeminormRegular.smul S (hP _) _)

structure OriginalU11WordFlux851 where
  read : W →ₗ[ℂ] D
  graphDense : OriginalWordGraphDense851 S (LinearMap.range read)
  P : Fin 4 → Module.End ℂ D
  Q : Fin 2 → Module.End ℂ D
  bar : Fin 2 → Module.End ℂ D
  pword : Fin 4 → Module.End ℂ W
  qword : Fin 2 → Module.End ℂ W
  bword : Fin 2 → Module.End ℂ W
  pRead : ∀ j w,P j (read w)=read (pword j w)
  qRead : ∀ i w,Q i (read w)=read (qword i w)
  bRead : ∀ i w,bar i (read w)=read (bword i w)
  pReg : ∀ j,ActualSeminormRegular S (P j)
  qReg : ∀ i,ActualSeminormRegular S (Q i)
  bReg : ∀ i,ActualSeminormRegular S (bar i)
  adjWord : ∀ i u v,⟪(read (qword i u):H),(read v:H)⟫_ℂ=
    ⟪(read u:H),(read (bword i v):H)⟫_ℂ
  mixedWord : ∀ i j w,read (qword i (bword j w)+bword j (qword i w)) =
    (2:ℂ) • bispinor P i j (read w)
  qqWord : ∀ i j w,read (qword i (qword j w)+qword j (qword i w))=0
  bbWord : ∀ i j w,read (bword i (bword j w)+bword j (bword i w))=0
  pqWord : ∀ j i w,read (pword j (qword i w))=read (qword i (pword j w))
  pbWord : ∀ j i w,read (pword j (bword i w))=read (bword i (pword j w))

variable (K:OriginalU11WordFlux851 (W:=W) S)

def OriginalU11WordFlux851.superalgebra : Superalgebra D where
  dense := S.resolution.dense
  P := K.P
  Q := K.Q
  bar := K.bar
  adj := by
    intro i x y
    apply originalGraphDense_adjoint851 S K.graphDense (K.qReg i) (K.bReg i) _ x y
    intro u v
    obtain ⟨u₀,hu⟩:=u.property
    obtain ⟨v₀,hv⟩:=v.property
    rw [←hu,←hv,K.qRead,K.bRead]
    exact K.adjWord i u₀ v₀
  mixed := by
    intro i j
    apply originalGraphDense_eq851 S K.graphDense
      (ActualSeminormRegular.add S (ActualSeminormRegular.mul S (K.qReg i) (K.bReg j))
        (ActualSeminormRegular.mul S (K.bReg j) (K.qReg i)))
      (ActualSeminormRegular.smul S (originalRegularBispinor851 S K.P K.pReg i j) 2)
    intro u
    obtain ⟨w,hw⟩:=u.property
    rw [←hw]
    simp only [LinearMap.add_apply,Module.End.mul_apply,K.qRead,K.bRead,
      LinearMap.smul_apply,←map_add]
    exact K.mixedWord i j w
  qq := by
    intro i j
    apply originalGraphDense_eq851 S K.graphDense
      (ActualSeminormRegular.add S (ActualSeminormRegular.mul S (K.qReg i) (K.qReg j))
        (ActualSeminormRegular.mul S (K.qReg j) (K.qReg i))) (originalRegularZero851 S)
    intro u
    obtain ⟨w,hw⟩:=u.property
    rw [←hw]
    simp only [LinearMap.add_apply,Module.End.mul_apply,K.qRead,←map_add,LinearMap.zero_apply]
    exact K.qqWord i j w
  bb := by
    intro i j
    apply originalGraphDense_eq851 S K.graphDense
      (ActualSeminormRegular.add S (ActualSeminormRegular.mul S (K.bReg i) (K.bReg j))
        (ActualSeminormRegular.mul S (K.bReg j) (K.bReg i))) (originalRegularZero851 S)
    intro u
    obtain ⟨w,hw⟩:=u.property
    rw [←hw]
    simp only [LinearMap.add_apply,Module.End.mul_apply,K.bRead,←map_add,LinearMap.zero_apply]
    exact K.bbWord i j w
  commQ := by
    intro j i
    apply originalGraphDense_eq851 S K.graphDense
      (ActualSeminormRegular.mul S (K.pReg j) (K.qReg i))
      (ActualSeminormRegular.mul S (K.qReg i) (K.pReg j))
    intro u
    obtain ⟨w,hw⟩:=u.property
    rw [←hw]
    simp only [Module.End.mul_apply,K.pRead,K.qRead]
    exact K.pqWord j i w
  commBar := by
    intro j i
    apply originalGraphDense_eq851 S K.graphDense
      (ActualSeminormRegular.mul S (K.pReg j) (K.bReg i))
      (ActualSeminormRegular.mul S (K.bReg i) (K.pReg j))
    intro u
    obtain ⟨w,hw⟩:=u.property
    rw [←hw]
    simp only [Module.End.mul_apply,K.pRead,K.bRead]
    exact K.pbWord j i w

theorem OriginalU11WordFlux851.generators
    (hGen:∀ (j:Fin 4) (v:D),HasDerivAt (fun t:ℝ=>S.U (t • coordinateAxis j) v)
      (Complex.I • (K.P j v:H)) 0) (j:Fin 4):
    IsTranslationGenerator S j ((K.superalgebra S).P j) :=
  actualTranslationGenerator_of_derivative S j (K.P j) (hGen j)

theorem OriginalU11WordFlux851.vacuum (empty:W)
    (hQ:∀ i,K.qword i empty=0) (hB:∀ i,K.bword i empty=0) (i:Fin 2):
    (K.superalgebra S).Q i (K.read empty)=0 ∧
      (K.superalgebra S).bar i (K.read empty)=0 := by
  change K.Q i (K.read empty)=0 ∧ K.bar i (K.read empty)=0
  rw [K.qRead,K.bRead,hQ,hB,map_zero]
  exact ⟨rfl,rfl⟩

#print axioms XuGap.NativeSchwartz.originalRegularZero851
#print axioms XuGap.NativeSchwartz.originalRegularSub851
#print axioms XuGap.NativeSchwartz.originalRegularBispinor851
#print axioms XuGap.NativeSchwartz.OriginalU11WordFlux851.superalgebra
#print axioms XuGap.NativeSchwartz.OriginalU11WordFlux851.generators
#print axioms XuGap.NativeSchwartz.OriginalU11WordFlux851.vacuum
end XuGap.NativeSchwartz
