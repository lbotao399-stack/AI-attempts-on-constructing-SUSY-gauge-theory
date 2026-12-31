import ActualOldRHSXiInstructionTransport432

/-! Exact physical lifted RHS ξ read covariance. The raw
instruction sample transform is the original actual bounded
displacement color field and auxiliary mark field, not new
site colors. Use integer lift t and its true 384-fold lift on
scaled auxiliary torus; thus no rounding/representative issue. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851 ActualRepairColorWord851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : NeZero (384*n):=⟨by have hh:=NeZero.ne n;omega⟩
variable (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(t:Index)(R:ℕ)
local notation "tn"=>nativeDisplacement (n:=n) t
local notation "ts"=>nativeDisplacement (n:=384*n) (384•t)

theorem actualOldXiNativeLiftAdd432 {k:ℕ}[NeZero k](x y:Index):
    nativeDisplacement (n:=k) (x+y)=nativeDisplacement x+nativeDisplacement y:=by
  funext j
  simp [nativeDisplacement,Pi.add_apply]

theorem actualOldXiAffineLiftRead432 {k:ℕ}[NeZero k](x:Index):
    actualOldXiAffineTorus432 p e (nativeDisplacement (n:=k) t) (nativeDisplacement x)=
      nativeDisplacement (signedAxis p e x+t):=by
  change actualOldXiSignedTorus432 p e (nativeDisplacement (n:=k) x)+nativeDisplacement t=_
  rw [actualOldXiNativeDisplacement432,actualOldXiNativeLiftAdd432]

theorem actualOldXiColorLiftTransport432(a:DisplacementFields (n:=n) R)
    (v x:Index)(hv:v≠0)(hR:∀j,|v j|≤(R:ℤ)):
    actualColorLift R (actualOldXiDisplacementFieldsPush432 p e tn R a)
      (signedAxis p e v) (signedAxis p e x+t)=actualColorLift R a v x:=by
  classical
  unfold actualColorLift
  rw [dif_pos ⟨signedAxisBound p e v R hR,signedAxisNeZero p e v hv⟩,
    dif_pos ⟨hR,hv⟩]
  let V:RecordDisplacement R:=⟨⟨v,hR⟩,hv⟩
  change actualCycleColor (signedAxis p e v)
    ((actualOldXiDisplacementFieldsPush432 p e tn R a) (actualOldXiDisplacementEquiv432 p e R V))
    (nativeDisplacement (signedAxis p e x+t))=actualCycleColor v (a V) (nativeDisplacement x)
  rw [←actualOldXiAffineLiftRead432 p e t x]
  exact actualOldXiDisplacementFieldsPushRead432 p e tn R a V (nativeDisplacement x)

variable {G:Type}[Group G][Fintype G]
def actualOldXiScaledMarksLiftEquiv432(g:G):ScaledMarks n G≃ScaledMarks n G where
  toFun m:=fun x=>g*m ((actualOldXiAffineTorus432 p e ts).symm x)
  invFun m:=fun x=>g⁻¹*m (actualOldXiAffineTorus432 p e ts x)
  left_inv m:=by funext x;simp [mul_assoc]
  right_inv m:=by funext x;simp [mul_assoc]

theorem actualOldXiAuxLiftTransport432(g:G)(m:ScaledMarks n G)(x z:Index):
    actualAuxLift (actualOldXiScaledMarksLiftEquiv432 p e t g m)
      (384•(signedAxis p e x+t)+signedAxis p e z)=
      g*actualAuxLift m (384•x+z):=by
  have h:384•(signedAxis p e x+t)+signedAxis p e z=
      signedAxis p e (384•x+z)+384•t:=by
    rw [map_add,map_nsmul,nsmul_add]
    abel
  rw [h]
  unfold actualAuxLift
  rw [←actualOldXiAffineLiftRead432 p e (384•t) (384•x+z)]
  simp [actualOldXiScaledMarksLiftEquiv432,ts]

def actualOldXiInstructionLiftEquiv432(g:G):
    (DisplacementFields (n:=n) R×ScaledMarks n G)≃
      (DisplacementFields (n:=n) R×ScaledMarks n G):=
  Equiv.prodCongr (actualOldXiDisplacementFieldsEquiv432 p e tn R)
    (actualOldXiScaledMarksLiftEquiv432 p e t g)

theorem actualOldXiInstructionLiftLaw432(g:G)(a:DisplacementFields (n:=n) R×ScaledMarks n G):
    instructionLaw R (actualOldXiInstructionLiftEquiv432 p e t R g a)=instructionLaw R a:=by
  unfold instructionLaw actualOldXiInstructionLiftEquiv432
  simp [actualOldXiDisplacementFieldsEquiv432,actualOldXiDisplacementFieldsPushLaw432,scaledMarkLaw]

/-- Exact actual finite law summation under physical signed
sample transform. Any actual observable can be composed with
this SAME transformed sample; not a new marginal law. -/
theorem actualOldXiInstructionLiftIntegral432(g:G)
    (f:DisplacementFields (n:=n) R×ScaledMarks n G→ℂ):
    (∑a:DisplacementFields (n:=n) R×ScaledMarks n G,
      (instructionLaw R a:ℂ)*f (actualOldXiInstructionLiftEquiv432 p e t R g a))=
    ∑a:DisplacementFields (n:=n) R×ScaledMarks n G,(instructionLaw R a:ℂ)*f a:=by
  simp_rw [←actualOldXiInstructionLiftLaw432 p e t R g]
  exact (actualOldXiInstructionLiftEquiv432 p e t R g).sum_comp
    (fun a=>(instructionLaw R a:ℂ)*f a)

end
end XuGap.ActualRepairInstructionOrbit851
