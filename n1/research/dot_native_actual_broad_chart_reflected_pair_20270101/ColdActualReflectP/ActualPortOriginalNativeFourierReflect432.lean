import ActualPortNativeFourierReflectGeneric432
import ActualPortOriginalNativeFourierGauge432
import YM.CF.Fixed.OneParticle
/-! Genuine original Fixed.reflectP and actual SU2 postC J specialize
the native Fourier anti-linear transform. Every reflected coefficient
is supported at the true partnerSite (including original anticut
orientation), not a guessed transpose or an unchanged lower index. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {B m:Side}
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]

theorem actualPortOriginalReflectCutFlip432(N:Side)(a:Axis)(i j:Single N)
    (h:i∈(Tset N)ᶜ ↔ j∈(Tset N)ᶜ):
    (YM.CF.Fixed.reflectP N a).val j i=0:=by
  let P:=YM.CF.Fixed.reflectP N a
  let s:=(Tset N)ᶜ
  have hcut:twist P (cutM s)=cutM sᶜ:=by
    have hh:=YM.CF.Fixed.reflectP_upper N a
    rw [←YM.CF.Fixed.Tset_upperIndices] at hh
    simpa [s] using hh
  have hc:P.val*cutM s=cutM sᶜ*P.val:=by
    calc
      _=(P.val*cutM s)*1:=by rw [mul_one]
      _=(P.val*cutM s)*(star P.val*P.val):=by rw [P.property.1]
      _=(P.val*cutM s)*star P.val*P.val:=by noncomm_ring
      _=_:=by rw [←twist_formula,hcut]
  have he:=congrArg (fun A:Op (Single N)=>A j i) hc
  simp only [cutM,Matrix.mul_diagonal,Matrix.diagonal_mul] at he
  change i∈s ↔ j∈s at h
  by_cases hi:i∈s
  · have hj:=h.mp hi
    simpa [hi,hj] using he
  · have hj:j∉s:=fun hj=>hi (h.mpr hj)
    simpa [hi,hj] using he.symm

theorem actualPortOriginalReflectSite432(N:Side)(a:Axis)(i j:Single N)
    (h:j.1.1≠YM.CF.Fixed.partnerSite N a i.1.1):
    (YM.CF.Fixed.reflectP N a).val j i=0:=by
  have he:YM.CF.Fixed.partnerSite N a j.1.1≠i.1.1:=by
    intro e
    apply h
    have hh:=congrArg (YM.CF.Fixed.partnerSite N a) e
    rw [YM.CF.Fixed.square_partnerSite] at hh
    exact hh
  rw [YM.CF.Fixed.reflect_readout,loveAt]
  simp only [unityP,Matrix.submatrix_apply,jump_apply]
  rw [if_neg (show ¬YM.CF.Scroll.Tofu (YM.CF.Fixed.reflShape a) N ((helix N j).1)=(helix N i).1 from he)]

theorem actualPortOriginalNativeFourierTheta432(X:Sheen m B)(a:Axis)(i:Single (CSide m B)):
    let N:=CSide m B
    let s:=(Tset N)ᶜ
    let J:=postC X*cutM s
    theta (YM.CF.Fixed.reflectP N a) (actualPortNativeFourierOp432 s J i)=
      ∑j,actualPortNativeReflectFourierCoeff432 s J (YM.CF.Fixed.reflectP N a) i j •
        actualPortNativeFourierOp432 s J j:=by
  intro N s J
  let C:=postC X
  have hc:Cᵀ= -C:=starC (hook X ∘ node) (fun i=>hookN X (node i))
  have hCr:cc C=C:=actualPortPostCReal432 N X
  have hU0:C*star C=1:=(LxxX X).2
  have hB:Commute (cutM sᶜ) C:=by unfold s;rw [compl_compl];exact stoneQ X
  have hB0:=actualPortMarkedComplementCommute432 s C hB
  obtain ⟨hJ,hSq,hLeft,hRight⟩:=actualPortMarkedChargeFourierData432 s C hc hCr hU0 hB0
  exact actualPortNativeThetaFourier432 s J _ (actualPortOriginalMarkedRightSupport432 X) hSq
    (actualPortOriginalReflectCutFlip432 N a) i

theorem actualPortOriginalReflectFourierCoeffLocal432(X:Sheen m B)(a:Axis)(i k:Single (CSide m B))
    (h:k.1.1≠YM.CF.Fixed.partnerSite (CSide m B) a i.1.1):
    actualPortNativeReflectFourierCoeff432 (Tset (CSide m B))ᶜ (postC X*cutM (Tset (CSide m B))ᶜ)
      (YM.CF.Fixed.reflectP (CSide m B) a) i k=0:=by
  let N:=CSide m B
  let s:=(Tset N)ᶜ
  let J:=postC X*cutM s
  unfold actualPortNativeReflectFourierCoeff432
  apply Finset.sum_eq_zero
  intro j hj
  apply Finset.sum_eq_zero
  intro l hl
  change star (actualPortNativeFourierBareCoeff432 s J i j) *
    actualPortNativeReflectBareCoeff432 s (YM.CF.Fixed.reflectP N a) j l *
    actualPortNativeBareFourierCoeff432 s J l k=0
  by_cases hji:j.1.1=i.1.1
  · by_cases hkl:k.1.1=l.1.1
    · have hp:l.1.1≠YM.CF.Fixed.partnerSite N a j.1.1:=by rw [hji,←hkl];exact h
      have hz:=actualPortOriginalReflectSite432 N a j l hp
      have hzero:actualPortNativeReflectBareCoeff432 s (YM.CF.Fixed.reflectP N a) j l=0:=by
        unfold actualPortNativeReflectBareCoeff432
        rw [hz]
        split_ifs <;> simp
      rw [hzero,mul_zero,zero_mul]
    · have hz:J l k=0:=actualPortOriginalJLocal432 X l k (Ne.symm hkl)
      have hne:l≠k:=fun e=>hkl (congrArg (fun p:Single N=>p.1.1) e.symm)
      have hzero:actualPortNativeBareFourierCoeff432 s J l k=0:=by
        unfold actualPortNativeBareFourierCoeff432
        rw [hz,if_neg hne]; split_ifs <;> rfl
      rw [hzero,mul_zero]
  · have hz:J i j=0:=actualPortOriginalJLocal432 X i j (Ne.symm hji)
    have hne:i≠j:=fun e=>hji (congrArg (fun p:Single N=>p.1.1) e.symm)
    have hzero:actualPortNativeFourierBareCoeff432 s J i j=0:=by
      unfold actualPortNativeFourierBareCoeff432
      rw [hz,if_neg hne,neg_zero]; split_ifs <;> rfl
    rw [hzero,star_zero,zero_mul,zero_mul]
end
end Paper
#print axioms Paper.actualPortOriginalReflectCutFlip432
#print axioms Paper.actualPortOriginalReflectSite432
#print axioms Paper.actualPortOriginalNativeFourierTheta432
#print axioms Paper.actualPortOriginalReflectFourierCoeffLocal432
