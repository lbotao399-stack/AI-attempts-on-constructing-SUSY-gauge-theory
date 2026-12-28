import XuGap.VacuumCut
import XuGap.ContinuumDomain

/-!
# One covariant continuum sector of the conditional implication

The Lorentz representation can be on a covering group. In particular
the rotation lifts are not required to descend to SO(3) on odd states.
The action on lower spatial indices is paired with the dual action
on spacetime. Euclidean index spaces in the definition only supply norms.
-/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {ι L : Type*} [Group L] [TopologicalSpace L]

/-- Spectral covariance is given on one group of lifts, including every
proper spatial rotation and every pure boost with positive Doppler factor. -/
structure LorentzAction (S : JointSpectrum H) (L : Type*) [Group L] [TopologicalSpace L] where
  momentum : L → FourMomentum → FourMomentum
  position : L → Momentum ≃ₗ[ℝ] Momentum
  motion : ∀ a, SpectralMotion S (momentum a)
  continuous : ∀ x : H, Continuous (fun a => (motion a).W x)
  one : ∀ x, (motion 1).W x = x
  product : ∀ a b x, (motion (a*b)).W x = (motion a).W ((motion b).W x)
  dual : ∀ a x p, translationWave (splitPosition (position a x)) (momentum a p) =
    translationWave (splitPosition x) p
  cone : ∀ a p, ‖p.2‖ ≤ p.1 → ‖(momentum a p).2‖ ≤ (momentum a p).1
  mass : ∀ a p, (momentum a p).1^2 - ‖(momentum a p).2‖^2 = p.1^2 - ‖p.2‖^2
  unitMomentum : ∀ p, momentum 1 p = p
  productMomentum : ∀ a b p, momentum (a*b) p = momentum a (momentum b p)
  rotation : ∀ R : Spatial ≃ₗᵢ[ℝ] Spatial, R.toLinearEquiv.det = 1 →
    ∃ a, momentum a = spatialTurn R
  boost : ∀ n : Spatial, ‖n‖ = 1 → ∀ u : ℝ, 0 < u → ∃ a, momentum a = rapidityMap n u
  bounded : ∀ a, ∃ K : ℝ, 0 ≤ K ∧ EnergyLipschitz (momentum a) K

variable (A : LorentzAction S L)

theorem LorentzAction.covariant (a : L) (x : Momentum) (v : H) :
    S.U (splitPosition (A.position a x)) ((A.motion a).W v) =
      (A.motion a).W (S.U (splitPosition x) v) :=
  (A.motion a).conjugate (A.dual a x) v

theorem LorentzAction.core (a : L) (x : S.resolution.smooth) :
    (A.motion a).W x ∈ S.resolution.smooth := by
  obtain ⟨K,hk,h⟩ := A.bounded a
  exact (A.motion a).smooth hk h x

include A in
theorem LorentzAction.turn (R : Spatial ≃ₗᵢ[ℝ] Spatial) (hr : R.toLinearEquiv.det = 1) :
    Nonempty (SpectralMotion S (spatialTurn R)) := by
  obtain ⟨a,ha⟩ := A.rotation R hr
  exact ⟨ha ▸ A.motion a⟩

include A in
theorem LorentzAction.speed (n : Spatial) (hn : ‖n‖ = 1) (u : ℝ) (hu : 0 < u) :
    Nonempty (SpectralMotion S (rapidityMap n u)) := by
  obtain ⟨a,ha⟩ := A.boost n hn u hu
  exact ⟨ha ▸ A.motion a⟩

theorem LorentzAction.invariant (a : L) (p : FourMomentum) :
    A.momentum a p ∈ jointSupport S.μ ↔ p ∈ jointSupport S.μ := by
  constructor
  · intro hp
    have h := (A.motion a⁻¹).support hp
    rwa [← A.productMomentum,inv_mul_cancel,A.unitMomentum] at h
  · exact (A.motion a).support

def JointSpectrum.translate (S : JointSpectrum H) (y : Momentum)
    (v : S.resolution.smooth) : S.resolution.smooth :=
  ⟨S.U (splitPosition y) v,S.U_smooth _ v.property⟩

def LorentzAction.transform (a : L) (x : S.resolution.smooth) : S.resolution.smooth :=
  ⟨(A.motion a).W x,A.core a x⟩

variable [CompleteSpace H]

structure ContinuumSector (S : JointSpectrum H) (L : Type*) [Group L] [TopologicalSpace L]
    (ι : Type*) where
  fields : ContinuumFields S.resolution ι
  action : LorentzAction S L
  cyclic : fields.cyclic
  ground : S.cut 0 fields.vacuum = fields.vacuum
  unique : ∀ v, ⟪(fields.vacuum : H),v⟫_ℂ = 0 →
    (∀ x, S.U (splitPosition x) v = v) → v = 0
  fixed : ∀ a, (action.motion a).W fields.vacuum = fields.vacuum
  generators : ∀ j, IsTranslationGenerator S j (fields.susy.P j)
  grading : ∀ x, Commute fields.grade.sign (S.U x)
  gradedMotion : ∀ a v, fields.grade.sign ((action.motion a).W v) =
    (action.motion a).W (fields.grade.sign v)
  charge : ∀ i x v, fields.susy.Q i (S.translate x v) = S.translate x (fields.susy.Q i v)
  chargeAdj : ∀ i x v, fields.susy.bar i (S.translate x v) = S.translate x (fields.susy.bar i v)
  translate : ∀ i x y u v, (fields.form i).read (x+y)
    (S.translate y u) (S.translate y v) = (fields.form i).read x u v
  mix : L → ι → ι →₀ ℂ
  transform : ∀ a i x u v, (fields.form i).read x u v =
    (mix a i).sum (fun j c => c * (fields.form j).read (action.position a x)
      (action.transform a u) (action.transform a v))

variable (X : ContinuumSector S L ι)

def ContinuumSector.translations : VacuumTranslations H :=
  S.translations X.fields.vacuum (S.fixed_of_ground X.ground) X.unique

theorem ContinuumSector.energy :
    EnergyCut (X.fields.susy.P 0) S.cut := (X.generators 0).cutoff

theorem ContinuumSector.charge_norm {e : ℝ} (he : 0 ≤ e) (i : Fin 2) :
    ‖X.fields.susy.cutQ X.energy he i‖ ≤ 2 * Real.sqrt e ∧
    ‖X.fields.susy.cutBar X.energy he i‖ ≤ 2 * Real.sqrt e :=
  X.fields.susy.op_norm X.energy he i

theorem ContinuumSector.vacuum_susy (i : Fin 2) :
    X.fields.susy.Q i X.fields.vacuum = 0 ∧ X.fields.susy.bar i X.fields.vacuum = 0 := by
  apply X.fields.susy.vacuum
  apply norm_eq_zero.mp
  exact le_antisymm ((X.energy.low 0 le_rfl _ X.ground).trans (by simp)) (norm_nonneg _)

theorem ContinuumSector.momentum (j : Fin 4) (v : S.resolution.smooth) :
    HasDerivAt (fun t : ℝ => S.U (t • coordinateAxis j) v)
      (Complex.I • (X.fields.susy.P j v : H)) 0 :=
  (X.generators j).derivative v

theorem ContinuumSector.vacuum_range_mass {d : ℝ} (hd : 0 < d) (hz : S.HP d = 0) :
    LinearMap.range (S.cut d).toLinearMap =
      Submodule.span ℂ ({(X.fields.vacuum : H)} : Set H) ∧
    ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 :=
  S.gap X.fields.vacuum X.fields.normalized X.ground X.unique X.action.speed hd hz

#print axioms XuGap.LorentzAction.covariant
#print axioms XuGap.LorentzAction.core
#print axioms XuGap.LorentzAction.turn
#print axioms XuGap.LorentzAction.speed
#print axioms XuGap.LorentzAction.invariant
#print axioms XuGap.ContinuumSector.energy
#print axioms XuGap.ContinuumSector.charge_norm
#print axioms XuGap.ContinuumSector.vacuum_susy
#print axioms XuGap.ContinuumSector.momentum
#print axioms XuGap.ContinuumSector.vacuum_range_mass

end XuGap
