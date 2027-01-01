import XuGap.ActualOriginalPoincareFiber
import XuGap.RotationPosition

/-!
# No new choice of momentum action

Duality for characters at every position determines the additive and
real-linear laws. This also supplies continuity on the finite-dimensional
momentum space without assuming a new spacetime representation.
-/

noncomputable section
open XuGap
open scoped InnerProductSpace
namespace SectorGap.Register

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group L] [TopologicalSpace L] {S : JointSpectrum H} (A : LorentzAction S L)

theorem flip (p q : FourMomentum) : translationWave p q = translationWave q p := by
  rw [translationWave,translationWave,real_inner_comm,mul_comm p.1]

theorem move_scale (c : ℝ) (p q : FourMomentum) :
    translationWave (c • p) q = translationWave p (c • q) := by
  simp only [translationWave,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    real_inner_smul_left,real_inner_smul_right]
  rw [mul_assoc,mul_left_comm]

theorem dual (g : L) (x : Momentum) (p : FourMomentum) :
    translationWave (A.momentum g p) (splitPosition (A.position g x)) =
      translationWave p (splitPosition x) := by
  rw [flip,A.dual,flip]

theorem detect (g : L) {p q : FourMomentum}
    (h : ∀ x, translationWave p (splitPosition (A.position g x)) =
      translationWave q (splitPosition (A.position g x))) : p = q := by
  apply wave_injective
  intro z
  simpa only [LinearEquiv.apply_symm_apply,actualJointMeasure_splitVector] using
    h ((A.position g).symm (jointVector z))

theorem momentum_add (g : L) (p q : FourMomentum) :
    A.momentum g (p+q) = A.momentum g p + A.momentum g q := by
  apply detect A g
  intro x
  rw [dual,translationWave_add,translationWave_add,dual,dual]

theorem momentum_smul (g : L) (c : ℝ) (p : FourMomentum) :
    A.momentum g (c • p) = c • A.momentum g p := by
  apply detect A g
  intro x
  rw [dual,move_scale,move_scale]
  have h := dual A g (c • x) p
  rw [map_smul] at h
  exact h.symm

def momentum (g : L) : FourMomentum →L[ℝ] FourMomentum :=
  LinearMap.toContinuousLinearMap
    { toFun := A.momentum g
      map_add' := momentum_add A g
      map_smul' := momentum_smul A g }

def poincare : ActualOriginalPoincareFiber (L := L) S where
  W g := (A.motion g).W
  G := momentum A
  P := A.position
  strong := A.continuous
  one := A.one
  prod := A.product
  dual := A.dual
  covariance := A.covariant
  cone := A.cone
  mass := A.mass
  GOne := A.unitMomentum
  GMul := A.productMomentum
  rotation := A.rotation
  boost := A.boost

theorem same_action : (poincare A).action = A := by
  cases A
  rfl

#print axioms SectorGap.Register.poincare
#print axioms SectorGap.Register.same_action

end SectorGap.Register
