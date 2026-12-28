import XuGap.BoostOrbitLaw

/-!
# Conjugation of bounded operators by a physical Lorentz lift
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}

def LorentzAction.pull (A : LorentzAction S L) (g : L) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _
    (A.motion g).W.symm.toContinuousLinearEquiv.toContinuousLinearMap
    (A.motion g).W.toContinuousLinearEquiv.toContinuousLinearMap

theorem LorentzAction.pull_apply (A : LorentzAction S L) (g : L) (Y : H →L[ℂ] H) (v : H) :
    A.pull g Y v = (A.motion g).W.symm (Y ((A.motion g).W v)) := rfl

theorem LorentzAction.pull_norm (A : LorentzAction S L) (g : L) : ‖A.pull g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro Y
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [A.pull_apply,LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using Y.le_opNorm ((A.motion g).W v)

theorem LorentzAction.pull_pair (A : LorentzAction S L) (g : L) (Y : H →L[ℂ] H) (u v : H) :
    ⟪u,A.pull g Y v⟫_ℂ = ⟪(A.motion g).W u,Y ((A.motion g).W v)⟫_ℂ := by
  rw [← (A.motion g).W.inner_map_map u,A.pull_apply,LinearIsometryEquiv.apply_symm_apply]

theorem LorentzAction.pull_transport (A : LorentzAction S L) (g : L)
    (x : Momentum) (Y : H →L[ℂ] H) :
    A.pull g (S.transport (A.position g x) Y) = S.transport x (A.pull g Y) := by
  apply ContinuousLinearMap.ext
  intro v
  apply (A.motion g).W.injective
  have h (y : Momentum) (u : H) :
      S.move (A.position g y) ((A.motion g).W u) = (A.motion g).W (S.move y u) :=
    A.covariant g y u
  simp only [A.pull_apply,S.transport_apply,ContinuousLinearMap.mul_apply,
    LinearIsometryEquiv.apply_symm_apply,← map_neg,h]
  rw [← h x,LinearIsometryEquiv.apply_symm_apply]

def LorentzAction.boostPush (A : LorentzAction S L) (g : L) (E : ℝ) (x : Momentum) :=
  (S.fullShift E x).comp (A.pull g)

theorem LorentzAction.boostPush_norm (A : LorentzAction S L) (g : L) (E : ℝ) (x : Momentum) :
    ‖A.boostPush g E x‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (S.fullShift_norm E x)).trans (A.pull_norm g))

theorem LorentzAction.boostPush_move (A : LorentzAction S L) (g : L) (he : 0 < E)
    (x : Momentum) (y : Spatial) (Y : H →L[ℂ] H) :
    A.boostPush g E x (S.transport (spaceVector y) Y) =
      S.fullShift E (x + A.unshift g y) (A.pull g Y) := by
  rw [LorentzAction.boostPush,ContinuousLinearMap.comp_apply,← A.place g y,A.pull_transport,
    S.fullShift_apply he.le,S.fullShift_apply he.le,← S.transport_cut,S.transport_add]

#print axioms XuGap.LorentzAction.pull_apply
#print axioms XuGap.LorentzAction.pull_norm
#print axioms XuGap.LorentzAction.pull_pair
#print axioms XuGap.LorentzAction.pull_transport
#print axioms XuGap.LorentzAction.boostPush_norm
#print axioms XuGap.LorentzAction.boostPush_move

end XuGap
