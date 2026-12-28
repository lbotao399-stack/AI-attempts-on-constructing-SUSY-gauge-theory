import LocalBounds.PrimitiveVector
/-! Realize the second odd field and both even primitive rows as
parity projections, using the same rotated exceptional field. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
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

theorem Compose.offset_odd (M : PointMultiplet q.physical V τ)
    (z : Z) (y : Spacetime) : D1.OddField M (offsetVector M z y) := by
  intro f
  simp [offsetVector,odd,lin,M.hbar,M.hJ]

theorem Compose.mixed_even (M : PointMultiplet q.physical V τ)
    (z : Z) (i : Fin 2) (f : τ) : M.smear f true (mixedVector M z i) = 0 := by
  simp [mixedVector,currentDerivative,D1.mix,D1.jz,D1.pz,M.hQ,M.hd,
    M.hJ,null_odd M z f]

def Compose.sampleRow (M : PointMultiplet q.physical V τ)
    (b : V) (z : Z) (i : Fin 2) (y : Z) : V :=
  det y (perp z) • plusWeight z i • b + det z y • mixedVector M z i

def Compose.samplePrimitive (M : PointMultiplet q.physical V τ)
    (b : V) (z : Z) (y : Spacetime) : V :=
  sampleRow M b z 0 (firstRow y) + sampleRow M b z 1 (secondRow y)

theorem Compose.sample_row (M : PointMultiplet q.physical V τ)
    (b : V) (z : Z) (i : Fin 2) (y : Z) (f : τ) :
    M.smear f false (sampleRow M b z i y) =
      rowPrimitive (M.fz f) z (perp z) (M.smear f false b) i y := by
  have h := test_mixed M f z i
  rw [testLinear,LinearMap.add_apply,mixed_even,add_zero] at h
  simp only [sampleRow,rowPrimitive,map_add,map_smul,h]

theorem Compose.sample_primitive (M : PointMultiplet q.physical V τ)
    (b : V) (z : Z) (y : Spacetime) (f : τ) :
    M.smear f false (samplePrimitive M b z y) =
      offsetPrimitive (M.fz f) z (perp z) (M.smear f false b) y := by
  rw [samplePrimitive,map_add,sample_row,sample_row]
  rfl

#print axioms XuGap.Compose.offset_odd
#print axioms XuGap.Compose.mixed_even
#print axioms XuGap.Compose.sample_row
#print axioms XuGap.Compose.sample_primitive
end XuGap
