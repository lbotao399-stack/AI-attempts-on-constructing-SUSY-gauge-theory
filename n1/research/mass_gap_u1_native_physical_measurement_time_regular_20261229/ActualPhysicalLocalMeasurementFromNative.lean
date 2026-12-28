import XuGap.ActualPhysicalPairSameCoreLocality
import XuGap.ActualNativeRowParity
import XuGap.ActualSameCoreMeasurementOrbit
import XuGap.ActualGlobalPointBlocksLocalSource
import XuGap.ActualNativeD3Contract

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
  (U : Ultrafilter ℕ) (e : ℕ→ℝ) (hp : ∀ n,0<e n)

theorem actualOriginalSmear_grade (i : ι) (f : SpaceTest) (a : ℂ) :
    X.fields.grade.core*(a • (X.fields.smear i f).act) =
      if X.fields.parity i then -((a • (X.fields.smear i f).act)*X.fields.grade.core)
      else (a • (X.fields.smear i f).act)*X.fields.grade.core := by
  let A := (X.fields.smear i f).act
  let p := X.fields.parity i
  have hg : X.fields.grade.core * A = if p then -(A * X.fields.grade.core) else A * X.fields.grade.core := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have h:=X.fields.odd_even i f v
    change (A (X.fields.grade.core v):H)=
      (if p then -X.fields.grade.sign else X.fields.grade.sign) (A v:H) at h
    cases hp' : p
    · simp only [hp',Bool.false_eq_true,if_false] at h ⊢
      change X.fields.grade.sign (A v:H)=(A (X.fields.grade.core v):H)
      exact h.symm
    · simp only [hp',if_true,ContinuousLinearMap.neg_apply] at h ⊢
      change X.fields.grade.sign (A v:H)=-(A (X.fields.grade.core v):H)
      rw [h,neg_neg]
  change X.fields.grade.core * (a • A) =
    if p then -((a • A)*X.fields.grade.core) else (a • A)*X.fields.grade.core
  rw [mul_smul_comm,hg,smul_mul_assoc]
  cases p <;> simp

theorem actualNative_spin_translate (x : Momentum) (z : ℂ)
    (v : (actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution.smooth) :
    let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
    let G:=actualNativeSuperalgebra X e hp U
    G.spin z (T.translate x v)=T.translate x (G.spin z v) := by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let G:=actualNativeSuperalgebra X e hp U
  obtain ⟨_,_,_,hQ,hB,_⟩:=actualNativeD3_contract X U e hp
  simp only [Superalgebra.spin,Superalgebra.spinQ,Superalgebra.spinBar,
    LinearMap.add_apply,LinearMap.smul_apply,hQ,hB]
  exact ((map_add (T.moveCore x) _ _).trans (by simp only [map_add,map_smul]; rfl)).symm

variable (i : ι) (a : ℝ) (w : WardLocality X.fields) (f₀ : ShortSeed (1/16))

include w in
set_option maxHeartbeats 3000000 in
theorem actualPhysicalLocalMeasurement_fromNative
    (hReg : ∀ (f:SpaceTest) (η:ℝ),0<η→η≤1→NativeSchwartz.LocalTest η f →
      ∀ LL:OriginalLocalPair S e (fun n=>(hp n).le),
      LL.F=actualScaledReadF X e i f (fun n=>↑((e n)^(-a))) →
      LL.G=actualScaledReadG X e i (actualConjugateSpaceTest f) (fun n=>↑((e n)^(-a))) →
      let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
      EnergyRegular (actualN T) (LL.act U S e (fun n=>(hp n).le) hp) ∧
      EnergyRegular (actualN T) (LL.back U S e (fun n=>(hp n).le) hp)) :
    let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
    let G:=actualNativeSuperalgebra X e hp U
    let grade:=actualNativeGrading X e hp U
    let pCut:EnergyCut (G.P 0) T.cut:=(actualNativeSuperalgebra_generators X e hp U 0).cutoff
    ActualPhysicalLocalMeasurement X U e hp i a G grade pCut f₀ (actualSlopeCost f₀.f) := by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let G:=actualNativeSuperalgebra X e hp U
  let grade:=actualNativeGrading X e hp U
  let pCut:EnergyCut (G.P 0) T.cut:=(actualNativeSuperalgebra_generators X e hp U 0).cutoff
  change ActualPhysicalLocalMeasurement X U e hp i a G grade pCut f₀ (actualSlopeCost f₀.f)
  intro f η hη hη' hf LL hLF hLG t ht
  let F:=LL.act U S e (fun n=>(hp n).le) hp
  let Fadj:=LL.back U S e (fun n=>(hp n).le) hp
  let p:=X.fields.parity i
  let g:=actualConjugateSpaceTest f
  let c:ℕ→ℂ:=fun n=>↑((e n)^(-a))
  obtain ⟨hfc,hRf⟩:=actualDiamond_support_radius η f hf
  have hRg:tsupport g⊆closedBall 0 η:=by simpa only [g,actualConjugateSpaceTest_tsupport] using hRf
  have hgc:HasCompactSupport (⇑g:Momentum→ℂ):=by
    change IsCompact (tsupport (⇑g:Momentum→ℂ))
    rw [actualConjugateSpaceTest_tsupport f]
    exact hfc
  obtain ⟨regF,regG⟩:=hReg f η hη hη' hf LL hLF hLG
  have hPar : grade.core*F=if p then -(F*grade.core) else F*grade.core := by
    change grade.core*(LL.act U S e (fun n=>(hp n).le) hp)=_
    rw [LL.act_eqRow U S e hp (LL.rowF S e hp)]
    apply actualNativeRow_parity U S e hp X LL.F (LL.rowF S e hp) p
    intro n
    rw [hLF]
    exact actualOriginalSmear_grade X i (actualScaleProfile (e n) f) (c n)
  have hParG : grade.core*Fadj=if p then -(Fadj*grade.core) else Fadj*grade.core := by
    change grade.core*(LL.back U S e (fun n=>(hp n).le) hp)=_
    rw [LL.back_eqRow U S e hp (LL.rowG S e hp)]
    apply actualNativeRow_parity U S e hp X LL.G (LL.rowG S e hp) p
    intro n
    rw [hLG]
    simpa only [p,X.fields.same i,actualScaledReadG] using
      (actualOriginalSmear_grade X (X.fields.conjugate i) (actualScaleProfile (e n) g) (star (c n)))
  have hLocal : ActualSameCoreLocality T G η F Fadj p :=
    actualPhysicalPair_sameCoreLocality X U e hp i f g c η hfc hgc hRf hRg w LL hLF hLG
  have hGrade (x : Momentum) (v : T.resolution.smooth):
      grade.core (T.translate x v)=T.translate x (grade.core v) := by
    apply Subtype.ext
    exact actualNativeGrade_translation U S e hp X (splitPosition x) v
  let A:=actualSameCoreReading T G grade η hη f₀ F Fadj (LL.adjoint U S e (fun n=>(hp n).le) hp)
    regF regG (actualNativeSuperalgebra_generators X e hp U) hGrade p hPar hParG t ht
  refine ⟨A,?_,⟨by norm_num,hη,?_⟩⟩
  · exact actualSameCoreReading_op T G grade η hη f₀ F Fadj (LL.adjoint U S e (fun n=>(hp n).le) hp)
      regF regG (actualNativeSuperalgebra_generators X e hp U) hGrade p hPar hParG t ht
  exact ⟨actualSameCoreMeasurementOrbit T G grade η hη f₀ F Fadj
    (LL.adjoint U S e (fun n=>(hp n).le) hp) regF regG (actualNativeSuperalgebra_generators X e hp U)
    (actualNative_spin_translate X U e hp) hGrade p hPar hParG hLocal 1 (by norm_num) t ht pCut⟩

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalSmear_grade
#print axioms XuGap.ActualUltraPreHilbert.actualNative_spin_translate
#print axioms XuGap.ActualUltraPreHilbert.actualPhysicalLocalMeasurement_fromNative
end ActualUltraPreHilbert
end XuGap
