import XuGap.OriginalU11FZFrame851
import XuGap.ActualOperators8Catalogue

/-! Literal tagged read of the same physical field after the exact
epsilon exchange. The normalized linear combinations are registered
as actual common class labels, as the original Operators8 catalogue
allows. -/
noncomputable section
namespace XuGap.NativeSchwartz
variable {H W:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] {S:JointSpectrum H}
  (F:ContinuumFields S.resolution (Bool×W))
  (G:Superalgebra S.resolution.smooth)
  (hG:F.susy=originalLowerPauli851 G)
  (R:SpaceTest→Bool→W→ₗ[ℂ]Module.End ℂ S.resolution.smooth)
  (hRead:∀ f p w,R f p w=(F.smear (p,w) f).act)
  (hParity:∀ i,F.parity i=i.1)
  (q b:Fin 2→Module.End ℂ W)
  (lam c:ℂ)

def originalPrimaryAdjointLabel851 (i:Fin 2):Module.End ℂ W :=
  if i=0 then (c*lam) • b 1 else (-(c*lam)) • b 0

omit [CompleteSpace H] in
theorem originalGradedDiff_neg851 {D:Submodule ℂ H}
    (A B:Module.End ℂ D) (p:Bool):
    gradedDiff (-A) B p=-(gradedDiff A B p) := by
  apply LinearMap.ext
  intro x
  cases p <;> simp [gradedDiff,oddDiff,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.neg_apply,Module.End.mul_apply,map_neg] <;> abel

variable
  (hQ:∀ (i:Fin 2) (f:SpaceTest) (p:Bool) (w:W),
    HasCompactSupport (⇑f:Momentum→ℂ) →
    gradedDiff (G.Q i) (R f p w) p=R f (!p) ((c:ℂ) • q i w))
  (hB:∀ (i:Fin 2) (f:SpaceTest) (p:Bool) (w:W),
    HasCompactSupport (⇑f:Momentum→ℂ) →
    gradedDiff (G.bar i) (R f p w) p=R f (!p) (originalPrimaryAdjointLabel851 b lam c i w))

include hG hB in
theorem originalLowerQ_exactRead851 (i:Fin 2) (f:SpaceTest) (p:Bool) (w:W)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    gradedDiff (F.susy.Q i) (R f p w) p=
      R f (!p) (originalFZLowerQ851 b lam c i w) := by
  rw [hG]
  fin_cases i
  · change gradedDiff (G.bar 1) (R f p w) p=_
    rw [hB 1 f p w hf]
    rfl
  · change gradedDiff (-G.bar 0) (R f p w) p=_
    rw [originalGradedDiff_neg851,hB 0 f p w hf]
    simp [originalPrimaryAdjointLabel851,originalFZLowerQ851,LinearMap.smul_apply,map_smul]

include hG hQ in
theorem originalLowerBar_exactRead851 (i:Fin 2) (f:SpaceTest) (p:Bool) (w:W)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)):
    gradedDiff (F.susy.bar i) (R f p w) p=
      R f (!p) (originalFZLowerBar851 q c i w) := by
  rw [hG]
  fin_cases i
  · change gradedDiff (G.Q 1) (R f p w) p=_
    rw [hQ 1 f p w hf]
    rfl
  · change gradedDiff (-G.Q 0) (R f p w) p=_
    rw [originalGradedDiff_neg851,hQ 0 f p w hf]
    simp [originalFZLowerBar851,LinearMap.smul_apply,map_smul]

def originalU11ActualOperators8Labels851 : ActualOperators8Labels F where
  qLabel := fun i pw=>(!pw.1,originalFZLowerQ851 b lam c i pw.2)
  barLabel := fun i pw=>(!pw.1,originalFZLowerBar851 q c i pw.2)
  qParity := fun _ _=>by rw [hParity,hParity]
  barParity := fun _ _=>by rw [hParity,hParity]
  qIdentity := by
    intro i pw f hf
    rcases pw with ⟨p,w⟩
    rw [hParity,←hRead,←hRead]
    exact originalLowerQ_exactRead851 F G hG R b lam c hB i f p w hf
  barIdentity := by
    intro i pw f hf
    rcases pw with ⟨p,w⟩
    rw [hParity,←hRead,←hRead]
    exact originalLowerBar_exactRead851 F G hG R q c hQ i f p w hf

#print axioms XuGap.NativeSchwartz.originalGradedDiff_neg851
#print axioms XuGap.NativeSchwartz.originalLowerQ_exactRead851
#print axioms XuGap.NativeSchwartz.originalLowerBar_exactRead851
#print axioms XuGap.NativeSchwartz.originalU11ActualOperators8Labels851
end XuGap.NativeSchwartz
