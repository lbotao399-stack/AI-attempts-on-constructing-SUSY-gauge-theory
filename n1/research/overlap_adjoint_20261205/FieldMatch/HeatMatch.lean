import HeatInward
import GeneratedProbes
import AxisMatch
import PolarDirection

/-!
# The same Hamiltonian, real supercharges and graded labels fix the measured net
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


omit [MeasurableSpace L] in
theorem heat_shared (P : PointFamily m Λ) (q : Charges g P.grade)
    (same : q.physical = Z.fields.susy) :
    (∀ d, 0 ≤ d → J.cut d = s.P d) ∧ J.cut 0 s.Ω = (s.Ω:H) ∧ heatTime m J := by
  have h (d : ℝ) (hd : 0 ≤ d) : J.cut d = s.P d := by
    apply ContinuousLinearMap.ext
    intro u
    exact congrArg (fun U : H →ₗ[ℂ] J.resolution.smooth => (U u:H))
      (shared_cut (P := P) q same hd).symm
  refine ⟨h,by rw [h _ le_rfl,s.fix le_rfl],?_⟩
  intro u
  change m.U (u • Hook.e 0) = J.U (-u,0)
  rw [axis_match (P := P) q same,JointSpectrum.move,← neg_smul,axis_split]
  change J.U ((-u) • ((1:ℝ),(0:Spatial))) = _
  simp

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}

omit [MeasurableSpace L] in
theorem heat_odd (W : ∀ i, DescendantWord C φ l (components z) i) (t : ℝ) (w : Momentum) :
    SingleParity F true (l (polar_series W t w)) := by
  intro u
  simp only [polar_series,map_sum,map_smul]
  apply Finset.sum_eq_zero
  intro i _
  rw [show (∑ k, (W i).c k t (spatial_reflection w) • F.smear u (!true) (l ((W i).v k))) = 0
    from Finset.sum_eq_zero fun k _ => by rw [(W i).odd k u,smul_zero]]
  rw [smul_zero]

include D in
theorem heat_from_label (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) {a : V} (ha : SingleParity F true a)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    heatField (resolved P) q true ρ (C.full a) := by
  let b := D.label true a
  have h := heat_site (resolved P) q b (x := 0) (ρ := ρ) (by simpa using hρ)
  have e : (resolved P).parity b = true := D.parity true a
  rw [e] at h
  obtain ⟨U,k,hU⟩ := h
  refine ⟨U,fun d hd => ?_,hU⟩
  have f : (m.tr d).orbit (((resolved P).point (D.label true a)).block d) 0 = U.block d := k d hd
  rw [Translations.origin,resolved_block,band_match (P := P) q same
    (compact_of_real q split (D.smear true a)) ha hd] at f
  exact f

omit [MeasurableSpace L] in
theorem heat_point_net (P : PointFamily m Λ) (q : Charges g P.grade)
    (same : q.physical = Z.fields.susy)
    (loc : P.Local g q.positive hookTests)
    (cyclic : (P.build g q.positive hookTests loc).HilbertCyclic) (var : rawVariations P q) :
    heatMeasured J s.Ω (heatRegion (P.build g q.positive hookTests loc))
      D3.measurementCost := by
  let Ψ := P.build g q.positive hookTests loc
  have ward : local_variation Ψ q := by
    apply variation_of_single
    intro x r _ a f hf z w
    exact Ψ.super_local q (point_variations (q := q) (loc := loc) var) (diamond x r) a f hf z w
  exact heat_measure Ψ q (Ψ.energy_cyclic g q.positive cyclic)
    (Ψ.strong_local (P.graphs g q.positive hookTests loc)) ward
    (fun d hd => (heat_shared P q same).1 d hd.le)

include D in
theorem heat_measured_net (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (loc : (resolved P).Local g q.positive hookTests)
    (cyclic : ((resolved P).build g q.positive hookTests loc).HilbertCyclic) :
    heatMeasured J s.Ω (heatRegion ((resolved P).build g q.positive hookTests loc))
      D3.measurementCost :=
  heat_point_net (resolved P) q same loc cyclic (D.variations same split)

#print axioms XuGap.EnergyUnits.heat_point_net
#print axioms XuGap.EnergyUnits.heat_shared
#print axioms XuGap.EnergyUnits.heat_odd
#print axioms XuGap.EnergyUnits.heat_from_label
#print axioms XuGap.EnergyUnits.heat_measured_net

end EnergyUnits
end XuGap
