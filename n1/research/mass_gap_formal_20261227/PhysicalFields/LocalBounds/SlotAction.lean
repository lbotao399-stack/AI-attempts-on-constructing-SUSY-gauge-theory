import LocalBounds.SlotDetect
/-! Descend an action to an invariant field quotient. Both inclusions
for the kernel follow by also applying the action of the inverse. -/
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

def Compose.quotientSpin (A : SL2 →* (V ≃ₗ[ℂ] V)) (K : Submodule ℂ V)
    (stable : ∀ r : SL2, ∀ {b}, b ∈ K → A r b ∈ K) :
    SL2 →* ((V ⧸ K) ≃ₗ[ℂ] (V ⧸ K)) where
  toFun r := Submodule.Quotient.equiv K K (A r) (by
    apply le_antisymm
    · rintro _ ⟨b,hb,rfl⟩
      exact stable r hb
    · intro b hb
      refine ⟨A r⁻¹ b,stable r⁻¹ hb,?_⟩
      change (A r * A r⁻¹) b = b
      rw [←map_mul,mul_inv_cancel,map_one]
      rfl)
  map_one' := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨b,rfl⟩ := K.mkQ_surjective x
    change K.mkQ (A 1 b) = K.mkQ b
    rw [map_one]
    rfl
  map_mul' r t := by
    apply LinearEquiv.ext
    intro x
    obtain ⟨b,rfl⟩ := K.mkQ_surjective x
    change K.mkQ (A (r*t) b) = K.mkQ (A r (A t b))
    rw [map_mul]
    rfl

theorem Compose.quotient_spin_apply (A : SL2 →* (V ≃ₗ[ℂ] V)) (K : Submodule ℂ V)
    (stable : ∀ r : SL2, ∀ {b}, b ∈ K → A r b ∈ K) (r : SL2) (b : V) :
    quotientSpin A K stable r (K.mkQ b) = K.mkQ (A r b) := rfl

#print axioms XuGap.Compose.quotient_spin_apply
end XuGap
