import LocalBounds.ReferenceDescent
/-! In every rotated frame, both the physical charge and the
grading act on the shell tensor quotient. The grading is the
central element of the actual spin representation. -/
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

theorem Compose.center_left (c : chargeColumns M A) (k : Fin 2) (b : V) :
    A spinCenter (M.Q k b) = -M.Q k (A spinCenter b) := by
  rw [c.1]
  fin_cases k <;> simp [spinCenter,matrixColumn,Matrix.one_apply,D1.mix]

theorem Compose.center_right (c : chargeColumns M A) (z : Z) (b : V) :
    A spinCenter (D1.barz M z b) = -D1.barz M z (A spinCenter b) := by
  rw [column_right c,central_dotted]
  simp [D1.barz,D1.mix,add_comm]

theorem Compose.center_pz (c : chargeColumns M A) (z : Z) (k : Fin 2) (b : V) :
    A spinCenter (D1.pz M z k b) = D1.pz M z k (A spinCenter b) := by
  have e := congrArg (A spinCenter) (mixed_column M z k b)
  rw [map_add,map_smul,center_right c,center_left c,center_left c,center_right c,
    map_neg,neg_neg,map_neg,neg_neg,mixed_column] at e
  exact smul_right_injective V (by norm_num : (2:ℂ) ≠ 0) e.symm

theorem Compose.rotated_qd (rot : pointRotations M R) (hz : det z (perp z) = 1)
    (k : Fin 2) (b : V) :
    (rotatedFields rot hz).q ((rotatedFields rot hz).d k b) =
      (rotatedFields rot hz).d k ((rotatedFields rot hz).q b) := by
  change D1.barz M (perp z) (D1.pz M (perp z) k b) =
    D1.pz M (perp z) k (D1.barz M (perp z) b)
  simp only [D1.barz,D1.pz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    stress_b_deriv]
  module

#print axioms XuGap.Compose.center_left
#print axioms XuGap.Compose.center_right
#print axioms XuGap.Compose.center_pz
#print axioms XuGap.Compose.rotated_qd
end XuGap
