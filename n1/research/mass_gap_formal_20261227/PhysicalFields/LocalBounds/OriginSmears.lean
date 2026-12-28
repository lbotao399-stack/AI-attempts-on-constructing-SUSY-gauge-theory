import LocalBounds.OriginDerivative
/-! Supply the real-smear interface on the very same energy bands.
The translation factors commute with each cut charge by taking adjoints
of the established dotted-charge identity. -/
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


variable {φ : Fields m hookTests Λ}
    {A B : hookTests.compact → Module.End ℂ D} {X Y : H →L[ℂ] H}

variable {C : Currents φ} {P : D1.Vec → D1.Vec → V}

def Compose.realFromTests (h : physicalSmears φ M encode)
    (raw : PhysicalHook.Primaries M C encode P) (a : Packet)
    (e : ℝ) (he : 0 < e) : D1.RealSmears M q.cut he.le where
  trans := m.tr e
  dual x := tr_left_star g he x
  left j x := (charge_motion q he j x).1.symm
  right j x := (charge_motion q he j x).2.symm
  read := readFromTests h e
  derivative i x := entry_direction h he i x (fun f hf => raw.derivative f hf i x)
  moll := a.p
  test n := encode (a.probe hookTests n)
  form n x u v := entry_packet (read_entry h he x) a n u v

theorem Compose.common_read (h : physicalSmears φ M encode)
    (raw : PhysicalHook.Primaries M C encode P) (a : Packet)
    (e : ℝ) (he : 0 < e) :
    (realFromTests h raw a e he).trans = m.tr e ∧
    (realFromTests h raw a e he).read = readFromTests h e ∧
    (realFromTests h raw a e he).test = fun n => encode (a.probe hookTests n) :=
  ⟨rfl,rfl,rfl⟩

theorem Compose.any_packet (h : physicalSmears φ M encode)
    (raw : PhysicalHook.Primaries M C encode P) (x : V) :
    x ∈ packetSpace M encode (readFromTests h) := by
  intro b e he u v hu hv
  exact fixed_test he (realFromTests h raw b e he) x hu hv

#print axioms XuGap.Compose.common_read
#print axioms XuGap.Compose.any_packet
end XuGap
