import LocalBounds.AxisEigen
import LocalBounds.AdjointWeight
import LocalBounds.ParentWeight

/-!
For the translation convention U(x) T(g) = T(g) U(g* x g),
a dotted supercharge transforms by the contragredient spinor.
Only that original chirality is assumed. Domain invariance and
adjunction supply the other weight on the same ray.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c d : Λ}
    {g : Generators m} (q : Charges g F.grade)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {ρ : ℝ} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}


variable {P : ℕ → Ops D} {M R : ℝ} {N : ℕ}

open UniformGradient


def Compose.dottedLaw {φ : Grading s} (q : Charges g φ) (T : SL2 → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ h z, ∀ u v : D, T h u = (v:H) →
    (spinCharge q.physical z v : H) = T h (spinCharge q.physical (pullSpinor h z) u)

omit [CompleteSpace H] in
theorem Compose.dotted_scale (S : Superalgebra D) (z : UniformGradient.Z) (c : ℂ) :
    spinCharge S (c • z) = c • spinCharge S z := by
  simp only [spinCharge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_add,smul_smul]

theorem Compose.dotted_weight (law : dottedLaw q T) (p : Probe L) :
    actionWeight (fun n e => T (spinBoost n e)) (rayAxis p.spinor) (1/2)
      (rayOp q p.spinor).dagger.act := by
  rw [ray_dagger]
  intro e he u v hu
  let G := spinBoost (rayAxis p.spinor) e
  have h := law G p.spinor u v hu
  let y := pullSpinor G p.spinor
  have ey : packetWeight (1/2) e • y = p.spinor := boost_eigenline p.normalized.1 he.1
  change T G (spinCharge q.physical p.spinor u) =
    packetWeight (1/2) e • (spinCharge q.physical p.spinor v : H)
  rw [h,← map_smul]
  apply congrArg (T G)
  have c := congrArg (spinCharge q.physical) ey
  rw [dotted_scale] at c
  exact congrArg Subtype.val (DFunLike.congr_fun c.symm u)

include unit mul strong motion in
theorem Compose.weyl_weights (law : dottedLaw q T) (p : Probe L) :
    rayWeightLaw q T (rayAxis p.spinor) p.spinor := by
  obtain ⟨X,ms,μ,S,action⟩ := translation_model g q.positive
  let B := spinBoosts action T unit mul strong motion
  have h := dotted_weight q T law p
  have k := adjoint_weight s (rayOp q p.spinor).dagger
    (fun e he v => boost_domain g B action (probe_axis p) he.1 v) h
  rw [Ops.involution] at k
  exact ⟨k,h⟩

#print axioms XuGap.Compose.dotted_scale
#print axioms XuGap.Compose.dotted_weight
#print axioms XuGap.Compose.weyl_weights
end XuGap
