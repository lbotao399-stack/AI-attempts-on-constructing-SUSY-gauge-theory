import LocalBounds.StressRelations
import LocalBounds.RayAxes
/-! The fields of the rotation Ward identity in any normalised
spin frame, formed inside the same point multiplet. -/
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

theorem Compose.mixed_column (M : PointMultiplet q.physical V τ) (p : Z) (i : Fin 2) (b : V) :
    D1.barz M p (M.Q i b) + M.Q i (D1.barz M p b) = (2:ℂ) • D1.pz M p i b := by
  simp only [D1.barz,D1.mix,D1.pz,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  linear_combination (norm := module) p.1 • M.mixed i 0 b + p.2 • M.mixed i 1 b

theorem Compose.bar_columns (M : PointMultiplet q.physical V τ) (p z : Z) (b : V) :
    D1.barz M p (D1.barz M z b) + D1.barz M z (D1.barz M p b) = 0 := by
  simp only [D1.barz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  linear_combination (norm := module)
    (p.1*z.1) • stress_b_pair M 0 0 b + (p.1*z.2) • stress_b_pair M 0 1 b +
    (p.2*z.1) • stress_b_pair M 1 0 b + (p.2*z.2) • stress_b_pair M 1 1 b

theorem Compose.anomaly_column (M : PointMultiplet q.physical V τ) (hz : det z (perp z) = 1) (i : Fin 2) :
    D1.barz M (perp z) (D1.jz M z i) - D1.barz M z (D1.jz M (perp z) i) = M.Q i M.X := by
  calc
    _ = det z (perp z) • (M.bar 1 (M.J i 0) - M.bar 0 (M.J i 1)) := by
      simp only [D1.barz,D1.mix,D1.jz,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,det]
      module
    _ = _ := by rw [hz,one_smul,M.anomaly_eq]

theorem Compose.adjoint_column (M : PointMultiplet q.physical V τ) (z : Z) :
    M.Q 1 (D1.jz M z 0) - M.Q 0 (D1.jz M z 1) = D1.barz M z M.Xstar := by
  simp only [D1.jz,D1.barz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  linear_combination (norm := module) z.1 • M.adj_eq 0 + z.2 • M.adj_eq 1

def Compose.rotatedFields (rot : pointRotations M R) (hz : det z (perp z) = 1) :
    RotationFields V where
  Q := M.Q
  q := D1.barz M (perp z)
  q' := D1.barz M z
  p := D1.pz M z
  d := D1.pz M (perp z)
  j := D1.jz M z
  l := D1.jz M (perp z)
  X := M.X
  Xstar := M.Xstar
  B := (-2*M.cX) • R (spinTurn z hz) M.Bstar
  QQ := M.fields.QQ
  qq' := bar_columns M (perp z) z
  sq b := by
    have h := bar_columns M z z b
    rw [←two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  qQ := mixed_column M (perp z)
  q'Q := mixed_column M z
  Qp i k b := by
    simp only [D1.pz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,stress_q_deriv]
  qp i b := by
    simp only [D1.barz,D1.pz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
      stress_b_deriv]
    module
  dQ i k b := by
    simp only [D1.pz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,stress_q_deriv]
  chiral := by
    simp only [D1.barz,D1.mix,LinearMap.add_apply,LinearMap.smul_apply,stress_chiral,
      smul_zero,add_zero]
  anomaly := anomaly_column M hz
  adj_j := adjoint_column M z
  adj_l := adjoint_column M (perp z)
  special := turn_curl M rot hz

theorem Compose.rotated_slots (rot : pointRotations M R) (hz : det z (perp z) = 1) :
    fieldSlots M (rotatedFields rot hz) z := ⟨rfl,fun _ => rfl⟩

#print axioms XuGap.Compose.mixed_column
#print axioms XuGap.Compose.bar_columns
#print axioms XuGap.Compose.anomaly_column
#print axioms XuGap.Compose.adjoint_column
#print axioms XuGap.Compose.rotated_slots
end XuGap
