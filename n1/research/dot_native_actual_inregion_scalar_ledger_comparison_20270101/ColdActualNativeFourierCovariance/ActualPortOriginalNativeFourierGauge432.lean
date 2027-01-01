import ActualPortNativeFourierGaugeGeneric432
import ActualPortOriginalBareSigmaBasis432
import ActualPortOriginalChargeIndependent432
import YM.CF.Brace.Fish
/-! Native actual SU2 one-particle gauge action preserves the original
chiral cut and actual fixed postC. Therefore the Fourier generator
covariance uses the genuine native J, not an independent gauge callback. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1200000
variable {B m:Side}

theorem actualPortNativeGaugeBlockCross432 (N:Side)(g:Site (More N)→E)(i j:Single N)
    (h:¬(i∈(Tset N)ᶜ ↔ j∈(Tset N)ᶜ)):(tradew N g).val i j=0:=by
  have hne:i.1≠j.1:=by
    intro he
    apply h
    rw [actualPortOriginalSigmaBasisCut432,actualPortOriginalSigmaBasisCut432,show i.1.2=j.1.2 from congrArg Prod.snd he]
  simp [tradew,jump_apply,hne]

theorem actualPortNativeGaugeCutCommute432 (N:Side)(g:Site (More N)→E):
    Commute (cutM (Tset N)ᶜ) (tradew N g).val:=by
  unfold Commute SemiconjBy cutM
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hi:i∈(Tset N)ᶜ <;> by_cases hj:j∈(Tset N)ᶜ
  · simp [hi,hj]
  · rw [actualPortNativeGaugeBlockCross432 N g i j (by simp [hi,hj])]
    simp
  · rw [actualPortNativeGaugeBlockCross432 N g i j (by simp [hi,hj])]
    simp
  · simp [hi,hj]

theorem actualPortNativeGaugeChargeInvariant432(X:Sheen m B)(g:Site (More (CSide m B))→E):
    (tradew (CSide m B) g).val*postC X*(tradew (CSide m B) g).valᵀ=postC X:=by
  change congrC (tradew (CSide m B) g) (postC X)=postC X
  rw [←post_glow]
  exact actualPortOriginalPostCIndependent432 (feast g X) X

theorem actualPortNativeGaugeJIntertwine432(X:Sheen m B)(g:Site (More (CSide m B))→E):
    let N:=CSide m B
    let J:=postC X*cutM (Tset N)ᶜ
    let A:=(tradew N g).val
    J*star A=Aᵀ*J:=by
  intro N J A
  let C:=postC X
  let B0:=cutM (Tset N)ᶜ
  have hA:star A*A=1:=(tradew N g).property.1
  have hC:C*star C=1:=(LxxX X).2
  have hr:cc C=C:=actualPortPostCReal432 N X
  have hs:Cᵀ= -C:=starC (hook X ∘ node) (fun i=>hookN X (node i))
  have hCstar:star C= -C:=by
    have h:star C=(cc C)ᵀ:=by ext i j;rfl
    rw [h,hr,hs]
  rw [hCstar,mul_neg] at hC
  have hC2:C*C= -(1:Op (Single N)):=by
    have hh:=congrArg Neg.neg hC
    simpa using hh
  have hCG:A*C*Aᵀ=C:=actualPortNativeGaugeChargeInvariant432 X g
  have h1:C*Aᵀ=star A*C:=by
    calc
      _=(star A*A)*(C*Aᵀ):=by rw [hA,one_mul]
      _=star A*(A*C*Aᵀ):=by noncomm_ring
      _=_:=by rw [hCG]
  have h2:C*star A=Aᵀ*C:=by
    calc
      _= -(C*star A*(C*C)):=by rw [hC2,mul_neg,mul_one,neg_neg]
      _= -(C*(star A*C)*C):=by noncomm_ring
      _= -(C*(C*Aᵀ)*C):=by rw [←h1]
      _= -((C*C)*Aᵀ*C):=by noncomm_ring
      _=_:=by rw [hC2,neg_mul,one_mul,neg_mul,neg_neg]
  have hB: B0*A=A*B0:=(actualPortNativeGaugeCutCommute432 N g).eq
  have hBstar:star B0=B0:=(cutM_idp _).isSelfAdjoint.star_eq
  have hb:=congrArg star hB
  rw [star_mul,star_mul,hBstar] at hb
  change C*B0*star A=Aᵀ*(C*B0)
  rw [mul_assoc,←hb,←mul_assoc,h2,mul_assoc]

theorem actualPortOriginalNativeFourierGauge432(X:Sheen m B)(g:Site (More (CSide m B))→E)(i:Single (CSide m B)):
    let N:=CSide m B
    let J:=postC X*cutM (Tset N)ᶜ
    twist (quantU (tradew N g)) (actualPortNativeFourierOp432 (Tset N)ᶜ J i)=
      ∑j,(tradew N g).val j i • actualPortNativeFourierOp432 (Tset N)ᶜ J j:=by
  intro N J
  exact actualPortNativeFourierGaugeGeneric432 _ _ _ (actualPortNativeGaugeBlockCross432 N g)
    (actualPortNativeGaugeJIntertwine432 X g) i
end
end Paper
#print axioms Paper.actualPortNativeGaugeBlockCross432
#print axioms Paper.actualPortNativeGaugeCutCommute432
#print axioms Paper.actualPortNativeGaugeChargeInvariant432
#print axioms Paper.actualPortNativeGaugeJIntertwine432
#print axioms Paper.actualPortOriginalNativeFourierGauge432
