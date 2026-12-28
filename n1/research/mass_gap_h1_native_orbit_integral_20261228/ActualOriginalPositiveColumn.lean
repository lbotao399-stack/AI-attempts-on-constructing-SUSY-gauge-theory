import XuGap.ActualOriginalNativeBlocks
import Mathlib.Analysis.InnerProductSpace.Adjoint
noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
def originalUncutColumn (G : ℕ → Module.End ℂ S.resolution.smooth) (m i : ℕ) : H →ₗ[ℂ] H :=
  S.resolution.smooth.subtype.comp ((G i).comp (originalSmoothCut S (e i*m)))

def originalBoundedColumn (G : ℕ → Module.End ℂ S.resolution.smooth) (m : ℕ) (C : ℝ)
    (hC : ∀ i v, ‖originalUncutColumn S e G m i v‖ ≤ C*‖v‖) (i : ℕ) : H →L[ℂ] H :=
  (originalUncutColumn S e G m i).mkContinuous C (hC i)

omit [CompleteSpace H] in
theorem originalBoundedColumn_apply (G : ℕ → Module.End ℂ S.resolution.smooth) (m : ℕ) (C : ℝ)
    (hC : ∀ i v, ‖originalUncutColumn S e G m i v‖ ≤ C*‖v‖) (i : ℕ) (v : H) :
    originalBoundedColumn S e G m C hC i v = (G i (originalSmoothCut S (e i*m) v):H) := rfl

omit [CompleteSpace H] in
theorem originalBoundedColumn_right (G : ℕ → Module.End ℂ S.resolution.smooth) (m : ℕ) (C : ℝ)
    (hC : ∀ i v, ‖originalUncutColumn S e G m i v‖ ≤ C*‖v‖) (i : ℕ) :
    originalBoundedColumn S e G m C hC i*S.cut (e i*m) = originalBoundedColumn S e G m C hC i := by
  ext v
  rw [ContinuousLinearMap.mul_apply,originalBoundedColumn_apply,originalBoundedColumn_apply]
  have heq : originalSmoothCut S (e i*m) (S.cut (e i*m) v) = originalSmoothCut S (e i*m) v := by
    apply Subtype.ext
    change S.cut (e i*m) (S.cut (e i*m) v)=S.cut (e i*m) v
    rw [← ContinuousLinearMap.mul_apply,S.nested (le_rfl : e i*(m:ℝ)≤e i*m)]
  rw [heq]

omit [CompleteSpace H] in
theorem originalCut_hermitian (a : ℝ) (x y : H) :
    ⟪S.cut a x,y⟫_ℂ = ⟪x,S.cut a y⟫_ℂ := by
  change ⟪S.read (energySymbol a) x,y⟫_ℂ = _
  have h : (fun p => star (energySymbol a p)) = energySymbol a := by
    funext p; unfold energySymbol; split <;> simp
  rw [S.starLaw (energySymbol_bounded _),h]
  rfl

variable (F G : ℕ → Module.End ℂ S.resolution.smooth)
    (h : ∀ (i : ℕ) (x y : S.resolution.smooth), ⟪(F i x:H),(y:H)⟫_ℂ = ⟪(x:H),(G i y:H)⟫_ℂ)

omit [CompleteSpace H] in
include h in
theorem originalNativeBlock_formal (l m i : ℕ) (x y : H) :
    ⟪originalNativeFieldBlock S e F l m i x,y⟫_ℂ =
      ⟪x,originalNativeFieldBlock S e G m l i y⟫_ℂ := by
  change ⟪S.cut (e i*l) (F i (originalSmoothCut S (e i*m) x)),y⟫_ℂ =
    ⟪x,S.cut (e i*m) (G i (originalSmoothCut S (e i*l) y))⟫_ℂ
  rw [originalCut_hermitian S (e i*l) _ y,← originalCut_hermitian S (e i*m) x _]
  exact h i (originalSmoothCut S (e i*m) x) (originalSmoothCut S (e i*l) y)

include h in
theorem originalBoundedColumn_adjoint (m l i : ℕ) (C : ℝ)
    (hC : ∀ i v, ‖originalUncutColumn S e G m i v‖ ≤ C*‖v‖) (v : H) :
    ContinuousLinearMap.adjoint (originalBoundedColumn S e G m C hC i) (S.cut (e i*l) v) =
      originalNativeFieldBlock S e F m l i v := by
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right,originalBoundedColumn_apply]
  change ⟪(G i (originalSmoothCut S (e i*m) x):H),S.cut (e i*l) v⟫_ℂ =
    ⟪x,S.cut (e i*m) (F i (originalSmoothCut S (e i*l) v))⟫_ℂ
  rw [← originalCut_hermitian S (e i*m)]
  have hs := congrArg (starRingEnd ℂ) (h i (originalSmoothCut S (e i*l) v) (originalSmoothCut S (e i*m) x))
  rw [inner_conj_symm,inner_conj_symm] at hs
  exact hs.symm

#print axioms XuGap.ActualUltraPreHilbert.originalBoundedColumn_apply
#print axioms XuGap.ActualUltraPreHilbert.originalBoundedColumn_right
#print axioms XuGap.ActualUltraPreHilbert.originalCut_hermitian
#print axioms XuGap.ActualUltraPreHilbert.originalNativeBlock_formal
#print axioms XuGap.ActualUltraPreHilbert.originalBoundedColumn_adjoint
end ActualUltraPreHilbert
end XuGap
