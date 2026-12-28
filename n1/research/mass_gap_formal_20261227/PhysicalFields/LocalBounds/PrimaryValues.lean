import LocalBounds.MeasurementGap
/-! Two primary presentations of the same measured currents give
the same projected reading on every positive energy band. -/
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
variable {φ : Fields m hookTests Λ} {C : Currents φ}
    {V' τ' : Type} [AddCommGroup V'] [Module ℂ V']
    {M' : PointMultiplet q.physical V' τ'} {encode' : Hook.S → τ'}
    {S : D1.Vec → D1.Vec → V} {S' : D1.Vec → D1.Vec → V'}

theorem Compose.primary_values (entries : physicalSmears φ M encode)
    (entries' : physicalSmears φ M' encode') (p : PhysicalHook.Primaries M C encode S)
    (p' : PhysicalHook.Primaries M' C encode' S') (o : Bool) (κ : ℝ) (i : D1.Index)
    (he : 0 < e) :
    D1.values M S (readFromTests entries) o κ i e =
      D1.values M' S' (readFromTests entries') o κ i e := by
  let b := D1.cart3 (D1.project (D1.raw M o κ S)) i.1 i.2.1 i.2.2
  let b' := D1.cart3 (D1.project (D1.raw M' o κ S')) i.1 i.2.1 i.2.2
  have eq : testFamily M encode b = testFamily M' encode' b' := by
    funext f
    exact (PhysicalHook.component p f.property o κ i.1 i.2.1 i.2.2).trans
      (PhysicalHook.component p' f.property o κ i.1 i.2.1 i.2.2).symm
  apply entry_unique (read_entry entries he b)
  rw [eq]
  exact read_entry entries' he b'

#print axioms XuGap.Compose.primary_values
end XuGap
