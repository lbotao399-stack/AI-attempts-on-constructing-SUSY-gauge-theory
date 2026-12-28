import XuGap.MomentumAction
import XuGap.InteriorBoost
import XuGap.PhysicalBand
import XuGap.ApartRegions
import XuGap.NestedShell

/-!
# Applying a Lorentz transformation to the spatial character of a transfer

The axes are adapted before the longitudinal boost. The same Lorentz
transformation acts on the two Hilbert vectors and on displacements.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type*} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E : ℝ}

structure AdaptedBoost (A : LorentzAction S L) (E : ℝ) where
  g : L
  axes : Momentum ≃ₗᵢ[ℝ] Momentum
  time : ∀ k, axes k 0 = k 0
  map : ∀ k, A.momentum g (splitPosition k) = forwardBoost E (axes k)

variable (B : AdaptedBoost A E)

def AdaptedBoost.pull (y : Spatial) : Momentum :=
  (A.position B.g).symm (spaceVector y)

theorem AdaptedBoost.phase (x k : Momentum) (y : Spatial) :
    offsetPhase k x * spatialPhase (boostSpace E (B.axes k)) y =
      offsetPhase k (x + B.pull y) := by
  rw [offsetPhase_add]
  apply congrArg
  have h := A.dual B.g (B.pull y) (splitPosition k)
  rw [B.map,show A.position B.g (B.pull y) = spaceVector y from
    (A.position B.g).apply_symm_apply _] at h
  have hh := scaled_phase 1 (splitPosition k) (B.pull y)
  rw [one_smul,one_smul,joint_split] at hh
  rw [hh,← h]
  change spatialPhase _ _ = timePhase 1 (0 * _ + ⟪y,boostSpace E (B.axes k)⟫_ℝ)
  rw [zero_mul,zero_add,timePhase,mul_one]
  rfl

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : ℝ} {P : Momentum → Y}

def AdaptedBoost.orbit (a : TransferBand T P) :
    BoostOrbit E (fun x y => P (x+B.pull y)) where
  axes := B.axes
  time := B.time
  waves := a.waves
  bound := a.M
  bounded n x y := by
    simp_rw [B.phase]
    exact a.bounded n _
  limit x y := by
    simp_rw [B.phase]
    exact a.limit _

#print axioms XuGap.AdaptedBoost.phase

end XuGap
