import LocalBounds.ColumnBoost
import LocalBounds.OddClosure

/-!
Realize an odd packet of the strict timelike estimate. All its
projections and flows come from the same joint spectrum. The field
is the uncut local time smear, the raw vector is a fixed band column.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)


def Compose.packetWeight (j e : ℝ) : ℂ := (Real.exp (-(Real.log e⁻¹ * j)) : ℂ)

def Compose.pointPacket (B : Boosts S) (D₀ : Point s) (L j : ℝ) (e : ℝ) : H :=
  packetWeight j e • s.P (L*e) (B.V Timelike.north (1/e) (D₀.block (2*L) s.Ω))

def Compose.oddPacket (B : Boosts S) (action : ∀ x, m.U x = S.U (-x))
    (A : Rotations S SU2) (D₀ : Point s) {adj : H} {r : ℝ}
    (h : shellLocal A (localColumn g pos D₀ b) adj r)
    {L : ℝ} (hL : 0 < L) (hs : 4*(2*L)*b.rOut ≤ 1)
    (j K : ℝ) (k : ℝ → Momentum → ℂ)
    (hk : ∀ᶠ e in lo, Integrable (k e) ∧ (∫ x, ‖k e x‖) ≤ K) :
    Timelike.OddPatch SU2 H j (fun e => physicalProj m Spectral.timelike
      (columnTest m (k e) (pointPacket B D₀ L j e))) where
  field := localizedSmear h
  L := L
  pos := hL
  raw := D₀.block (2*L) s.Ω
  flow := B.flow (by positivity : 0 ≤ 2*L)
  bump := b
  short := hs
  smear _ hm sub := point_window_flow g pos B action (by positivity : 0 < 2*L)
    D₀ b hm (fun p hp => (sub p hp).2)
  region := timelikeRegion L
  meas e _ := timelike_region_meas L e
  origin _ he _ hu := timelike_region_origin he.1 hu
  K := K
  kernel := k
  orbit e x := boostOrbit B e ((2*Real.pi) • x)
  strong e v := (boost_orbit_strong B e v).comp (continuous_const.smul continuous_id)
  test := hk
  boost := by
    filter_upwards [self_mem_nhdsWithin,hk] with e he hv
    exact column_boost g B action hL he hv.1 _ _

omit [CompleteSpace H] in
theorem Compose.odd_packet_read {j : ℝ} {u v : ℝ → H}
    (P : Timelike.OddPatch SU2 H j u) (eq : v =ᶠ[lo] u) :
    Timelike.OddRead SU2 j v := by
  refine ⟨1,fun _ => u,fun _ => ⟨P⟩,?_⟩
  simpa only [Fin.sum_univ_one] using eq

theorem Compose.weight_conjugate (j e : ℝ) : conj (packetWeight j e) = packetWeight j e :=
  Complex.conj_ofReal _

#print axioms XuGap.Compose.odd_packet_read
#print axioms XuGap.Compose.weight_conjugate
end XuGap
