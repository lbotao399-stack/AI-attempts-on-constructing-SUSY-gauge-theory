import LocalBounds.Subband
import LocalBounds.WilsonImage
/-! Absorb the order of each N column independently at energy one,
then compress the resulting unweighted expansion to all lower cuts. -/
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

variable {W : ℝ → ℕ → Ops D} {n : ℕ} {B : WilsonWord (Op H)}

def Compose.unitRadial (s : Sector D) (W : ℝ → ℕ → Ops D) : Prop :=
  ∃ (n : ℕ) (B : WilsonWord (Op H)), bandRestored s zero_lt_one W n B.field

theorem Compose.unit_restored_value (s : Sector D) (n : ℕ) (B : Op H) (u v : H) :
    graphValue s 0 (restoreBand s n 1 B) (s.cut.core zero_le_one u) (s.cut.core zero_le_one v) =
    graphValue s n B (s.cut.core zero_le_one u) (s.cut.core zero_le_one v) := by
  conv_lhs =>
    unfold graphValue
    rw [pow_zero,Module.End.one_apply,Module.End.one_apply,restore_matrix s zero_le_one]
  change graphValue s n B (s.cut.core zero_le_one (s.P 1 u))
    (s.cut.core zero_le_one (s.P 1 v)) = _
  rw [subband_core s zero_lt_one le_rfl zero_lt_one,subband_core s zero_lt_one le_rfl zero_lt_one]

theorem Compose.unit_unweighted (h : bandRestored s zero_lt_one W n B.field) :
    bandRestored s zero_lt_one W 0 (wilsonImage (restoreBand s n 1) B).field := by
  intro t ht u v
  rw [wilson_image,unit_restored_value]
  exact h t ht u v

theorem Compose.column_restrict :
    unitRadial s W ↔ ∃ B : WilsonWord (Op H), ∀ e, ∀ he : e ∈ Ioc (0:ℝ) 1,
      bandRestored s he.1 W 0 B.field := by
  constructor
  · rintro ⟨n,B,h⟩
    exact ⟨wilsonImage (restoreBand s n 1) B,fun _ he =>
      subband_restored (unit_unweighted h) he.1 he.2⟩
  rintro ⟨B,h⟩
  exact ⟨0,B,h 1 ⟨zero_lt_one,le_rfl⟩⟩

#print axioms XuGap.Compose.unit_restored_value
#print axioms XuGap.Compose.unit_unweighted
#print axioms XuGap.Compose.column_restrict
end XuGap
