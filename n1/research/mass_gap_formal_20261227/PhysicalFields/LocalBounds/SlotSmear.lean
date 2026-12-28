import LocalBounds.SpinSlotAction
import LocalBounds.SampleWard
import LocalBounds.WardRotation
/-! One covariance rule for the two measured parts of every field.
Only pairs of vectors simultaneously in the indicated domains are used. -/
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

def Compose.slotCovariant (T : SL2 → H ≃ₗᵢ[ℂ] H) (M : PointMultiplet q.physical V τ)
    (encode : Hook.S → τ) (A : SL2 →* (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ h p b (f : hookTests.compact) (u v x y : D), T h u = (x:H) → T h v = (y:H) →
    ⟪x,M.smear (encode (spinTestFunction h f)) p b y⟫_ℂ =
      ⟪u,M.smear (encode f) p (A (spinTranspose h) b) v⟫_ℂ

theorem Compose.slot_component {ι : Type} {X : ι → V} {ρ : SL2 → ι → ι}
    (cov : slotCovariant T M encode A)
    (action : ∀ h i, A (spinTranspose h) (X i) = X (ρ h i)) :
    smearCovariant T M encode X ρ := by
  intro h i f hf u v x y hx hy
  rw [←action]
  simp only [D1.tested,LinearMap.add_apply,inner_add_right]
  exact congrArg₂ (· + ·) (cov h false (X i) ⟨f,hf⟩ u v x y hx hy)
    (cov h true (X i) ⟨f,hf⟩ u v x y hx hy)

theorem Compose.slot_turns (sample : sampleLabels M encode label)
    (cover : sampleCover M encode) (cov : slotCovariant T M encode A)
    (h : SL2) : smearTurns F q h (T h) := by
  intro i
  obtain ⟨b,hb⟩ := cover i
  let c := (A (spinTranspose h)).symm b
  refine ⟨1,fun _ => label (F.parity i) c,fun _ => 1,fun _ => (sample _ c).1,?_⟩
  intro f u v x y hx hy
  rw [Fin.sum_univ_one,one_mul,hb f,(sample _ _).2]
  have eq := cov h (F.parity i) c f u v x y hx hy
  rw [show A (spinTranspose h) c = b from LinearEquiv.apply_symm_apply _ _] at eq
  exact eq.symm

#print axioms XuGap.Compose.slot_component
#print axioms XuGap.Compose.slot_turns
end XuGap
