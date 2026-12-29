import XuGap.OriginalU11PointHeatWard851
import XuGap.OriginalU11ActualLabelsFromWords851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {H V W:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
 {S:JointSpectrum H} (K:OriginalU11RawFlux851 (V:=V) S)

def originalU11PointHeatMatrix851 (M N:OriginalU06HeatFamily851 S) (p:Bool)
    (q b:Module.End ℂ V):Prop :=
    ∀ (n:ℕ) (x:Momentum) (u v:V),
      (if p then
        ⟪S.move (-x) (K.read (b v)),M.matrix (originalWordHeatTime851 n) (S.move (-x) (K.read u))⟫_ℂ+
        ⟪S.move (-x) (K.read v),M.matrix (originalWordHeatTime851 n) (S.move (-x) (K.read (q u)))⟫_ℂ
      else
        ⟪S.move (-x) (K.read (b v)),M.matrix (originalWordHeatTime851 n) (S.move (-x) (K.read u))⟫_ℂ-
        ⟪S.move (-x) (K.read v),M.matrix (originalWordHeatTime851 n) (S.move (-x) (K.read (q u)))⟫_ℂ)=
        ⟪S.move (-x) (K.read v),N.matrix (originalWordHeatTime851 n) (S.move (-x) (K.read u))⟫_ℂ

variable (F:ContinuumFields S.resolution (Bool×W))
  (hG:F.susy=K.physicalLower S)
  (M:Bool→W→OriginalU06HeatFamily851 S)
  (R:SpaceTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (hM:∀ f p w,R f p w=originalU06ActualSmear851 (M p w) f)
  (hRead:∀ f p w,R f p w=(F.smear (p,w) f).act)
  (hParity:∀ i,F.parity i=i.1)
  (q b:Fin 2→Module.End ℂ W) (lam c:ℂ)

def originalU11ActualOperators8Heat851
    (hQ:∀ i p w,originalU11PointHeatMatrix851 K (M p w) (M (!p) (c•q i w)) p (K.q i) (K.bar i))
    (hB:∀ i p w,originalU11PointHeatMatrix851 K (M p w)
      (M (!p) (originalPrimaryAdjointLabel851 b lam c i w)) p (K.bar i) (K.q i)) :
    ActualOperators8Labels F := by
  apply originalU11ActualOperators8FromWords851 K F hG R hRead hParity
    (fun f p w=>by rw [hM]; exact originalU06ActualSmear_regular851 (M p w) f) q b lam c
  · intro i f p w hf u v
    simp only [hM]
    exact originalU11CompactPointWard851 S K (M p w) (M (!p) (c•q i w)) f p (K.q i) (K.bar i)
      (originalU11HeatWard_toPoint851 S (M p w) K (M (!p) (c•q i w)) p (K.q i) (K.bar i) (hQ i p w)) u v
  · intro i f p w hf u v
    simp only [hM]
    exact originalU11CompactPointWard851 S K (M p w) (M (!p) (originalPrimaryAdjointLabel851 b lam c i w)) f p
      (K.bar i) (K.q i)
      (originalU11HeatWard_toPoint851 S (M p w) K
        (M (!p) (originalPrimaryAdjointLabel851 b lam c i w)) p (K.bar i) (K.q i) (hB i p w)) u v

#print axioms originalU11ActualOperators8Heat851
end
end XuGap.NativeSchwartz
