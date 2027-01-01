import ActualPortPhysicalCARGeneratorGauge432
import ActualPortPhysicalAmbientCARExt432
/-! True physical local PRE CAR fields are gauge equivariant under the
same original tradew action. The raw F and native real-basis CAR
generators transform in the identical real representation, and their
literal color contraction pays every local strength or bilinear term. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortAdjointOrthogonalRows432(g:E)(i j:Fin 3):
    ∑a:Fin 3,actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 g) i a*
      actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 g) j a=if i=j then 1 else 0:=by
  have h: (actualPortRealColorHom432 g).val*star (actualPortRealColorHom432 g).val=1:=(actualPortRealColorHom432 g).property.2
  rw [actualPortRealColorHomLiteral432] at h
  have he:=congrArg (fun A:Op (Fin 3)=>A i j) h
  simpa only [Matrix.mul_apply,Matrix.star_apply,actualPortAdjointReal432,Matrix.one_apply] using he

theorem actualPortPhysicalPreCARPairGauge432(X:Sheen m B)(g:Site (More (CSide m B))→E)
    (x:Site (CSide m B))(b c:SpinIdx):
    twist (quantU (tradew (CSide m B) g))
      (∑a:Fin 3,actualPortPhysicalCARGen432 X x b a*actualPortPhysicalCARGen432 X x c a)=
      ∑a:Fin 3,actualPortPhysicalCARGen432 X x b a*actualPortPhysicalCARGen432 X x c a:=by
  let A:=actualPortTargetAdjoint432 (actualPortSU2MatrixEquiv432 (g (node x)))
  let f:=actualPortPhysicalCARGen432 X x b
  let h:=actualPortPhysicalCARGen432 X x c
  simp only [map_sum,map_mul,actualPortPhysicalCARGeneratorGauge432]
  change (∑a:Fin 3,(∑i:Fin 3,A i a•f i)*(∑j:Fin 3,A j a•h j))=
    ∑a:Fin 3,f a*h a
  simp_rw [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_smul,show ∀j:Fin 3,(∑a:Fin 3,A i a*A j a)=if i=j then (1:ℂ) else 0
    from actualPortAdjointOrthogonalRows432 (g (node x)) i]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Ne.symm hji]
  · simp

theorem actualPortPhysicalPreCARLocalBilinear432(X:Sheen m B)(U:Skin m B)(x:Site (CSide m B))(upper:Bool):
    actualPortPhysicalPreCARLocal432 X U x (.bilinear upper)=
      ∑b:SpinIdx,∑c:SpinIdx,star (actualPortBilinearSpin432 upper b c) •
        (∑a:Fin 3,actualPortPhysicalCARGen432 X x b a*actualPortPhysicalCARGen432 X x c a):=by
  unfold actualPortPhysicalPreCARLocal432 actualPortPhysicalPreSigmaLocal432 actualPortPhysicalCARGen432
  simp only [actualPortPhysicalSigmaSum432,actualPortPhysicalSigmaSmul432,actualPortPhysicalSigmaMul432,map_sum,map_smul,map_mul,actualPortCCSum432,cc_smul,cc_mul,Finset.smul_sum]

theorem actualPortPhysicalPreCARLocalGauge432(X:Sheen m B)(U:Skin m B)(g:Site (More (CSide m B))→E)
    (x:Site (CSide m B))(f:ActualPortFieldLight432):
    actualPortPhysicalPreCARLocal432 X (gauge g U) x f=
      twist (quantU (tradew (CSide m B) g)) (actualPortPhysicalPreCARLocal432 X U x f):=by
  cases f with
  | bilinear upper=>
    rw [actualPortPhysicalPreCARLocalBilinear432,actualPortPhysicalPreCARLocalBilinear432]
    simp_rw [map_sum,twist_scalar,actualPortPhysicalPreCARPairGauge432]
  | strength rho sigma b=>
    rw [actualPortPhysicalPreCARLocalStrength432,actualPortPhysicalPreCARLocalStrength432]
    simp_rw [show ∀a:Fin 3,actualPortPhysicalCARGenCoeff432 X x b a=actualPortPhysicalCARGen432 X x b a from fun _=>rfl,
      actualPortMarkedStrengthGeometry432,actualPortNativePhysicalStrengthGauge432,map_sum,twist_scalar,actualPortPhysicalCARGeneratorGauge432]
    simp_rw [star_sum,star_mul',actualPortAdjointReal432,Finset.sum_smul,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro c hc
    congr 1
    ring
end
end Paper
#print axioms Paper.actualPortAdjointOrthogonalRows432
#print axioms Paper.actualPortPhysicalPreCARPairGauge432
#print axioms Paper.actualPortPhysicalPreCARLocalBilinear432
#print axioms Paper.actualPortPhysicalPreCARLocalGauge432
