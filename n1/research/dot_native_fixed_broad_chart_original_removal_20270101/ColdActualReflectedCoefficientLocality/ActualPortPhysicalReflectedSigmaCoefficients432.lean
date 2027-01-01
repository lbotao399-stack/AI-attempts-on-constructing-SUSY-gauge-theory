import ActualPortPhysicalReflectedSigma432
import ActualPortOriginalPhysicalSigmaInverse432
/-! Explicit physical-color coefficients of each reflected sigma
generator. The exact inverse of the native Majorana basis is site-local;
combined with the actual reflected Fourier coefficients this proves
the reflected polynomial is supported on the genuine partnerSite
rather than an arbitrary ambient generator family. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1100000
variable {B m:Side}
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

def actualPortOriginalSigmaInverseCoeff432(N:Side)(q:Single N)(p:Tx N (Fin 3)):ℂ:=
  ((star (actualPortColorChange432 N actualPortMajoranaColorUnit432).val)ᵀ) p
    ((actualPortPhysicalSingleEquiv432 N).symm q)

theorem actualPortOriginalSigmaInverseCoeffLocal432(N:Side)(q:Single N)(p:Tx N (Fin 3))
    (h:p.1≠q.1.1):actualPortOriginalSigmaInverseCoeff432 N q p=0:=by
  unfold actualPortOriginalSigmaInverseCoeff432
  rw [Matrix.transpose_apply,Matrix.star_apply]
  have hsite:p.1≠((actualPortPhysicalSingleEquiv432 N).symm q).1:=h
  simp [actualPortColorChange432,jump_apply,hsite]

theorem actualPortOriginalSigmaInverseGen432(N:Side)[LinearOrder (Tx N (Fin 3))](q:Single N):
    actualPortOriginalToPhysicalSigma432 N (actualPortGrassGen432 q)=
      ∑p,actualPortOriginalSigmaInverseCoeff432 N q p • actualPortGrassGen432 p:=by
  letI:DecidableEq (Tx N (Fin 3)):=(inferInstance:LinearOrder (Tx N (Fin 3))).toDecidableEq
  unfold actualPortOriginalToPhysicalSigma432
  rw [actualPortExteriorReindexGen432]
  unfold actualPortGrassGen432
  rw [ExteriorAlgebra.map_apply_ι]
  let S:Op (Tx N (Fin 3)):=(star (actualPortColorChange432 N actualPortMajoranaColorUnit432).val)ᵀ
  let q0:Tx N (Fin 3):=(actualPortPhysicalSingleEquiv432 N).symm q
  have h:S.toLin' (Pi.single q0 1)=∑ p,actualPortOriginalSigmaInverseCoeff432 N q p • (Pi.single p 1:Tx N (Fin 3)→ℂ):=by
    ext p
    simp only [Matrix.toLin'_apply,Matrix.mulVec_single_one,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single p]
    · simp [actualPortOriginalSigmaInverseCoeff432,S,q0]
    · intro z hz hzp
      simp [hzp,Ne.symm hzp]
    · simp
  change ExteriorAlgebra.ι ℂ (S.toLin' (Pi.single q0 1))=_
  rw [h,map_sum]
  simp only [map_smul]

def actualPortPhysicalReflectedGenCoeff432(X:Sheen m B)(i:Axis)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3)
    (p:Tx (CSide m B) (Fin 3)):ℂ:=
  let N:=CSide m B
  let s:=(Tset N)ᶜ
  let J:=postC X*cutM s
  ∑c:Fin 3,∑q:Single N,
    star (actualPortAdjointLightMajoranaIntertwiner432 a c *
      actualPortNativeReflectFourierCoeff432 s J (YM.CF.Fixed.reflectP N i) ((x,b),(0,c)) q) *
        actualPortOriginalSigmaInverseCoeff432 N q p

theorem actualPortPhysicalReflectedGenCoeffLocal432(X:Sheen m B)(i:Axis)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3)
    (p:Tx (CSide m B) (Fin 3))(h:p.1≠YM.CF.Fixed.partnerSite (CSide m B) i x):
    actualPortPhysicalReflectedGenCoeff432 X i x b a p=0:=by
  unfold actualPortPhysicalReflectedGenCoeff432
  apply Finset.sum_eq_zero
  intro c hc
  apply Finset.sum_eq_zero
  intro q hq
  by_cases he:p.1=q.1.1
  · have hq':q.1.1≠YM.CF.Fixed.partnerSite (CSide m B) i x:=by rwa [←he]
    rw [actualPortOriginalReflectFourierCoeffLocal432 X i ((x,b),(0,c)) q hq',mul_zero,star_zero,zero_mul]
  · rw [actualPortOriginalSigmaInverseCoeffLocal432 _ _ _ he,mul_zero]

theorem actualPortPhysicalReflectedSigmaGenPhysical432(X:Sheen m B)(i:Axis)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3):
    actualPortOriginalToPhysicalSigma432 (CSide m B) (actualPortPhysicalReflectedSigmaGen432 X i x b a)=
      ∑p,actualPortPhysicalReflectedGenCoeff432 X i x b a p • actualPortGrassGen432 p:=by
  unfold actualPortPhysicalReflectedSigmaGen432 actualPortOriginalToPhysicalSigma432
  simp only [map_sum,map_smul]
  have hgen:∀q:Single (CSide m B),
      (ExteriorAlgebra.map ((star (actualPortColorChange432 (CSide m B) actualPortMajoranaColorUnit432).val)ᵀ).toLin')
        (actualPortExteriorReindex432 (actualPortPhysicalSingleEquiv432 (CSide m B)).symm (actualPortGrassGen432 q))=
        ∑p,actualPortOriginalSigmaInverseCoeff432 (CSide m B) q p • actualPortGrassGen432 p:=
    actualPortOriginalSigmaInverseGen432 (CSide m B)
  simp_rw [hgen,Finset.smul_sum,smul_smul,actualPortPhysicalReflectedGenCoeff432,Finset.sum_smul]
  let H(c:Fin 3)(q:Single (CSide m B))(p:Tx (CSide m B) (Fin 3)):actualPortGrass432 (Tx (CSide m B) (Fin 3)):=
    (star (actualPortAdjointLightMajoranaIntertwiner432 a c *
      actualPortNativeReflectFourierCoeff432 (Tset (CSide m B))ᶜ (postC X*cutM (Tset (CSide m B))ᶜ)
        (YM.CF.Fixed.reflectP (CSide m B) i) ((x,b),(0,c)) q) *
      actualPortOriginalSigmaInverseCoeff432 (CSide m B) q p) • actualPortGrassGen432 p
  change (∑c,∑q,∑p,H c q p)=∑p,∑c,∑q,H c q p
  calc
    _=∑c,∑p,∑q,H c q p:=by apply Finset.sum_congr rfl;intro c hc;exact Finset.sum_comm
    _=_:=Finset.sum_comm

theorem actualPortPhysicalReflectedSigmaGenLocalPhysical432(X:Sheen m B)(i:Axis)(x:Site (CSide m B))(b:SpinIdx)(a:Fin 3):
    actualPortOriginalToPhysicalSigma432 (CSide m B) (actualPortPhysicalReflectedSigmaGen432 X i x b a)=
      ∑p:SpinIdx×Fin 3,actualPortPhysicalReflectedGenCoeff432 X i x b a (YM.CF.Fixed.partnerSite (CSide m B) i x,p.1,p.2) •
        actualPortGrassGen432 (YM.CF.Fixed.partnerSite (CSide m B) i x,p.1,p.2):=by
  rw [actualPortPhysicalReflectedSigmaGenPhysical432,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (YM.CF.Fixed.partnerSite (CSide m B) i x)]
  · intro y hy hne
    apply Finset.sum_eq_zero
    intro p hp
    rw [actualPortPhysicalReflectedGenCoeffLocal432 X i x b a (y,p.1,p.2) hne,zero_smul]
  · simp
end
end Paper
#print axioms Paper.actualPortOriginalSigmaInverseCoeffLocal432
#print axioms Paper.actualPortOriginalSigmaInverseGen432
#print axioms Paper.actualPortPhysicalReflectedGenCoeffLocal432
#print axioms Paper.actualPortPhysicalReflectedSigmaGenPhysical432
#print axioms Paper.actualPortPhysicalReflectedSigmaGenLocalPhysical432
