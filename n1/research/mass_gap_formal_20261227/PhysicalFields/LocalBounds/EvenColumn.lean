import LocalBounds.TransferExtension
import LocalBounds.Columns

/-!
One physical even column.  The actual common energy cut is retained
when rotating the two charges.  The vacuum derivative on arbitrary
compact profiles follows from the finite-band translation action.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {L : Finset Chart} {v : ℂ} {ρ j : ℝ} {R : Op H}
    {X Y : ℝ → Op H} {z : Z}


theorem Compose.even_column (q : Charges g φ) (hz : det z (perp z) = 1)
    (comm : ∀ e (he : 0 < e) i, Commute R (q.physical.cutQ q.cut he.le i) ∧
      Commute R (q.physical.cutBar q.cut he.le i))
    (hρ : 0 < ρ) (χ : ℝ → CompactTransfer) (U A : ℝ → Op H)
    (hs : ∀ e k, k ∈ tsupport (χ e).f → rayCoordinate z k ≠ 0)
    (inv : ∀ e, 0 < e → A e = transferLine m e (U e) (fun k =>
      ((e*ρ : ℝ) : ℂ) * ((χ e).f k * (rayCoordinate z k : ℂ)⁻¹)))
    (inner : ∀ᶠ e in lo, ∀ he : 0 < e,
      let S := rayAlgebra q.physical hz
      X e = S.cutQ q.cut he.le 0 * A e - A e * S.cutQ q.cut he.le 0 ∧
      Y e = S.cutBar q.cut he.le 0 * A e - A e * S.cutBar q.cut he.le 0)
    (hx : Timelike.OddRead SU2 (j+1/2) (fun e => R (X e s.Ω)))
    (hy : Timelike.OddRead SU2 (j+1/2) (fun e => R (Y e s.Ω))) :
    Timelike.EvenRead SU2 j (fun e => R (operatorTest m e (χ e) (U e) s.Ω)) := by
  refine ⟨1,fun _ e => R (operatorTest m e (χ e) (U e) s.Ω),fun _ => ⟨?_⟩,?_⟩
  · refine {
      core := D
      S := rayAlgebra q.physical hz
      P := s.P
      cut := q.cut
      Ω := s.Ω
      ground := by change q.physical.P 0 s.Ω = 0; rw [q.time,s.ground]
      fixed := fun _ he => s.fix he.le
      T := R
      comm := fun e he => ray_cut_comm q.physical hz q.cut he.le R (comm e he)
      s := ρ
      pos := hρ
      d := rayCoordinate z
      χ := χ
      B := fun e => transferLine m e (U e)
      support := Eventually.of_forall hs
      read := Eventually.of_forall fun e => by rw [transfer_line]
      translate := Eventually.of_forall fun e he f => vacuum_translate q hz he (U e) f
      A := A
      inverse := ?_
      X := fun e => R (X e s.Ω)
      Y := fun e => R (Y e s.Ω)
      inner := ?_
      oddQ := hx
      oddBar := hy }
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact inv e he
    · filter_upwards [inner] with e h
      intro he
      rw [(h he).1,(h he).2]
      exact ⟨rfl,rfl⟩
  · simp only [Fin.sum_univ_one,EventuallyEq.rfl]

#print axioms XuGap.Compose.even_column
end XuGap
