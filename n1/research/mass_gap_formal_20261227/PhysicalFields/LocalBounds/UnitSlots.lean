import LocalBounds.FieldColumns
import LocalBounds.CenterGrade
/-! A unit in the scalar field algebra is stationary. Two ways to
obtain this: the native identity law on all tests, or the normalised
measurements and parity on separating compact tests only. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

theorem Compose.stationary_identity
    (unit : ∀ f p, ∃ r : ℂ, M.smear f p one = r • 1) (i j : Fin 2) :
    M.deriv i j one = 0 := by
  apply M.detects
  intro f p
  obtain ⟨r,eq⟩ := unit f p
  rw [M.hd,eq,map_smul,Superalgebra.deriv,translationAction_one,smul_zero,map_zero]

theorem Compose.stationary_sample (unit : unitSample M encode one)
    (even : pureSample M encode false one)
    (sep : compactKernel M encode = ⊥) (i j : Fin 2) :
    M.deriv i j one = 0 := by
  suffices M.deriv i j one ∈ compactKernel M encode by
    rwa [sep,Submodule.mem_bot] at this
  intro f p
  rw [M.hd]
  cases p
  · rw [unit f,map_smul,Superalgebra.deriv,translationAction_one,smul_zero]
  · rw [show M.smear (encode f) true one = 0 from even f,map_zero]

theorem Compose.stationary_center (stat : slotStatistics M encode A)
    (unit : unitSample M encode one) (center : A spinCenter one = one)
    (sep : compactKernel M encode = ⊥) (i j : Fin 2) : M.deriv i j one = 0 :=
  stationary_sample unit (stat false one (by rw [center]; simp [Continuum.sign])) sep i j

#print axioms XuGap.Compose.stationary_identity
#print axioms XuGap.Compose.stationary_sample
#print axioms XuGap.Compose.stationary_center
end XuGap
