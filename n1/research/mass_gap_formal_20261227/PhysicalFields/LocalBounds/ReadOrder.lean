import LocalBounds.OddPower
import LocalBounds.PacketMatch

/-!
# Low-energy orders for the actual compressed point multiplet

No closedness of the space of fields with a given exponent is used.
We use finite linear combinations at fixed exponent, and take test
limits before estimating that order.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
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
local notation "OpH" => H →L[ℂ] H


def Compose.powerSpace (read : ℝ → V →ₗ[ℂ] Op H) (Δ : ℝ) : Submodule ℂ V where
  carrier := {u | ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ Ioc (0:ℝ) 1, ‖read e u‖ ≤ C * e^Δ}
  zero_mem' := by exact ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro x y ⟨C,hC,hx⟩ ⟨K,hK,hy⟩
    refine ⟨C+K,add_nonneg hC hK,fun e he => ?_⟩
    rw [map_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx e he) (hy e he))
  smul_mem' := by
    rintro c x ⟨C,hC,hx⟩
    refine ⟨‖c‖ * C,mul_nonneg (norm_nonneg _) hC,fun e he => ?_⟩
    rw [map_smul,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx e he) (norm_nonneg _)

theorem Compose.power_read {X : Point s} {y : V} {Δ : ℝ}
    (h : ∀ e, 0 < e → X.block e = read e y) (hΔ : 0 ≤ Δ) :
    singlePower X Δ ↔ y ∈ powerSpace read Δ := by
  constructor
  · rintro ⟨C,_,hc,hx⟩
    exact ⟨C,hc,fun e he => by rw [← h e he.1]; exact hx e he⟩
  · rintro ⟨C,hc,hx⟩
    exact ⟨C,hΔ,hc,fun e he => by rw [h e he.1]; exact hx e he⟩

def Compose.offsetVector (M : PointMultiplet q.physical V τ) (z : Z) (w : Spacetime) : V :=
  odd M UniformGradient.north z (firstRow w) + odd M south z (secondRow w)

theorem Compose.offset_tested (M : PointMultiplet q.physical V τ)
    (f : τ) (z : Z) (w : Spacetime) :
    D1.tested M f (offsetVector M z w) = offsetField (M.fz f) z w := by
  simp [D1.tested,offsetVector,UniformGradient.north,south,odd,lin,M.hbar,M.hJ,
    offsetField,rowField,spinCurrent,spinVariation,FZ.c₁,M.common,map_add,map_smul]
  module

#print axioms XuGap.Compose.power_read
#print axioms XuGap.Compose.offset_tested
end XuGap
