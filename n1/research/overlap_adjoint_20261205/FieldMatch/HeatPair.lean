import HeatControl
import HeatMatch
import TraceFields

/-!
# The reflected estimate for both ordered products after the polar subtraction
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace L] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {φ one : V} {v : ℂ} {encode : Hook.S → τ} {z : UniformGradient.Z}
    {hz : det z (perp z) = 1} {ℓ : Fin 4 → Λ} {w : Momentum}
variable {A q} (D : GradedLabels A P q encode)

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {x : ℕ → ℝ → physicalSite q z w}
    (W : ∀ i, DescendantWord C φ l (components z) i)

def heatPolar (W : ∀ i, DescendantWord C φ l (components z) i) (w : Momentum)
    (t : ℝ) := C.full (l (polar_series W t w))

def heatPair (x : ℕ → ℝ → physicalSite q z w) (t e : ℝ) := inwardU x e t

theorem heat_pair_difference {U V' : ℝ → ℝ → H →L[ℂ] H} (t : ℝ)
    (h : heatField P q true ((1/2) * Real.exp (-t)) (U t))
    (k : heatField P q true ((1/2) * Real.exp (-t)) (V' t)) :
    heatField P q true ((1/2) * Real.exp (-t)) ((U - V') t) :=
  heat_subtract h k

include D in
theorem heat_pair_control (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents (resolved P) ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (test : heatTests J s.Ω (heatPair x) (heatPolar W w)) :
    ∃ p : ℝ, 0 < p ∧ ∀ δ : ℝ, 0 < δ → δ < p →
      ∃ b : ℕ, heatControl J (heatPair x - heatPolar W w) δ b := by
  obtain ⟨cut,hg,time⟩ := heat_shared P q same
  refine heat_control (P := resolved P) (q := q) (U := heatPair x) (V := heatPolar W w) loc hg (fun d hd => cut d hd.le) time
    (heat_measured_net D same split loc cyclic) ?_ test
  intro t _
  refine heat_pair_difference (P := resolved P) (q := q) (U := heatPair x) (V' := heatPolar W w) t ?_ ?_
  · unfold heatPair
    exact heat_inward (P := resolved P) (q := q) loc hw hu hx hs ha t
  · unfold heatPolar
    exact heat_from_label D same split (heat_odd W t w) (by positivity)

include D in
theorem heat_pair_error (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents (resolved P) ℓ v x)
    (hs : P.parity (ℓ 0) = false) (ha : P.parity (ℓ 1) = true)
    (test : heatTests J s.Ω (heatPair x) (heatPolar W w)) :
    ∀ d, 0 < d → spatial_error W w d (inwardU x d) := by
  obtain ⟨p,hp,h⟩ := heat_pair_control D W same split loc cyclic hw hu hx hs ha test
  obtain ⟨_,_,k⟩ := h (p/2) (half_pos hp) (half_lt_self hp)
  exact fun _ hd => norm_spatial_error W (k _ hd)

#print axioms XuGap.EnergyUnits.heat_pair_difference
#print axioms XuGap.EnergyUnits.heat_pair_control
#print axioms XuGap.EnergyUnits.heat_pair_error

end EnergyUnits
end XuGap
