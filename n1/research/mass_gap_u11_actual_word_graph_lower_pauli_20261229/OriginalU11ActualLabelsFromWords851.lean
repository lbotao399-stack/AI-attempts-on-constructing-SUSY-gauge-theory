import XuGap.OriginalU11RawWordWard851

/-! Exact original normalized label action is determined by the
literal raw reflected OS spectator matrix Ward identities, not by an
additional assumed smooth-core operator identity. -/
noncomputable section
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H V W:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [CompleteSpace H] [AddCommGroup V] [Module ℂ V]
 [AddCommGroup W] [Module ℂ W] {S:JointSpectrum H}
 (K:OriginalU11RawFlux851 (V:=V) S)
 (F:ContinuumFields S.resolution (Bool×W))
 (hG:F.susy=K.physicalLower S)
 (R:SpaceTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
 (hRead:∀ f p w,R f p w=(F.smear (p,w) f).act)
 (hParity:∀ i,F.parity i=i.1)
 (hReg:∀ f p w,ActualSeminormRegular S (R f p w))
 (q b:Fin 2→Module.End ℂ W) (lam c:ℂ)

def originalU11WordQMatrix851:Prop :=
 ∀ (i:Fin 2) (f:SpaceTest) (p:Bool) (w:W),
   HasCompactSupport (⇑f:Momentum→ℂ) → ∀ u v:V,
   (if p then
    ⟪(R f p w (K.read u):H),(K.read (K.bar i v):H)⟫_ℂ+
      ⟪(R f p w (K.read (K.q i u)):H),(K.read v:H)⟫_ℂ
    else ⟪(R f p w (K.read u):H),(K.read (K.bar i v):H)⟫_ℂ-
      ⟪(R f p w (K.read (K.q i u)):H),(K.read v:H)⟫_ℂ)
   =⟪(R f (!p) (c • q i w) (K.read u):H),(K.read v:H)⟫_ℂ

def originalU11WordBarMatrix851:Prop :=
 ∀ (i:Fin 2) (f:SpaceTest) (p:Bool) (w:W),
   HasCompactSupport (⇑f:Momentum→ℂ) → ∀ u v:V,
   (if p then
    ⟪(R f p w (K.read u):H),(K.read (K.q i v):H)⟫_ℂ+
      ⟪(R f p w (K.read (K.bar i u)):H),(K.read v:H)⟫_ℂ
    else ⟪(R f p w (K.read u):H),(K.read (K.q i v):H)⟫_ℂ-
      ⟪(R f p w (K.read (K.bar i u)):H),(K.read v:H)⟫_ℂ)
   =⟪(R f (!p) (originalPrimaryAdjointLabel851 b lam c i w) (K.read u):H),(K.read v:H)⟫_ℂ

def originalU11ActualOperators8FromWords851
    (hQ:originalU11WordQMatrix851 K R q c)
    (hB:originalU11WordBarMatrix851 K R b lam c):
    ActualOperators8Labels F :=
  originalU11ActualOperators8Labels851 F ((K.wordFlux S).superalgebra S) hG
    R hRead hParity q b lam c
    (fun i f p w hf=>
      originalRawWord_qWard851 S K _ _ (hReg f p w) (hReg f (!p) _) i p (hQ i f p w hf))
    (fun i f p w hf=>
      originalRawWord_barWard851 S K _ _ (hReg f p w) (hReg f (!p) _) i p (hB i f p w hf))

#print axioms XuGap.NativeSchwartz.originalU11ActualOperators8FromWords851
end XuGap.NativeSchwartz
