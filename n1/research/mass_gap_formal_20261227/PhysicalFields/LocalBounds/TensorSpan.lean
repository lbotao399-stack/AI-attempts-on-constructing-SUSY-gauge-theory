import LocalBounds.DottedPowers
import LocalBounds.HighSpace
import LocalBounds.Polarization

/-!
# The pure dotted part of spin k+3/2

No rotated spanning list is supplied. A symmetric covariant tensor
and actual odd labels on its normalized diagonal give all entries
by finite polarization, including vanishing signed spinor sums.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

open UniformGradient
local notation "OpH" => H →L[ℂ] H
variable {k h : ℕ} {X Y : ℝ → H →L[ℂ] H} {z z₀ : UniformGradient.Z}

def Compose.physicalTensor (T : SL2 → H ≃ₗᵢ[ℂ] H) (F : PointFamily m Λ)
    (A : dottedTensor D k) : Prop :=
  (∀ (w : Fin k → UniformGradient.Z) (e : Equiv.Perm (Fin k)), A (w ∘ e) = A w) ∧
  tensorCovariant T A ∧
  ∀ z, direction z 0 = 1 → ∃ a, F.parity a = true ∧
    ∀ u v, (F.point a).form u v = A (fun _ => z) u v

theorem Compose.tensor_diagonal (hz₀ : direction z₀ 0 = 1)
    (A : dottedTensor D (2*k+3)) (ha : physicalTensor T F A) (z : UniformGradient.Z) :
    A (fun _ => z) ∈ highSpace T F := by
  obtain ⟨c,y,hy,rfl⟩ := spinor_scale hz₀ z
  obtain ⟨a,hp,eq⟩ := ha.2.2 y hy
  have wt := power_weight T A ha.2.1 hy (P:=F.point a) eq
  rw [show ((↑(2*k+3:ℕ):ℝ)/2) = ((↑(k+1:ℕ):ℝ)+1/2) by push_cast; ring] at wt
  rw [diagonal_scale]
  refine (highSpace T F).smul_mem _ (Submodule.subset_span ?_)
  exact ⟨a,⟨hp,rayAxis y,k+1,ray_axis_unit hy,by omega,wt⟩,
    funext fun u => funext fun v => (eq u v).symm⟩

theorem Compose.tensor_span (hz₀ : direction z₀ 0 = 1)
    (A : dottedTensor D (2*k+3)) (ha : physicalTensor T F A)
    (w : Fin (2*k+3) → UniformGradient.Z) : A w ∈ highSpace T F := by
  obtain ⟨c,eq⟩ := symmetric_powers A ha.1 w
  rw [eq]
  exact (highSpace T F).sum_mem fun u _ =>
    (highSpace T F).smul_mem (c u) (tensor_diagonal T hz₀ A ha _)

#print axioms XuGap.Compose.tensor_diagonal
#print axioms XuGap.Compose.tensor_span
end XuGap
