import WilsonVelocity
import WilsonRadial

/-!
# The actual radial velocities from positive time and the two odd columns
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C₀ : MultipletChart Z₀ F}
    {m₀ : Motion s} {g₀ : Generators m₀} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (q : Charges g₀ P₀.grade)


open Continuum (hookTests Point space)
variable {A B : Point s} {v : ℂ} {U T : V}

open UniformGradient
variable {φ one : V} {z₀ : Z} {w : Momentum} {ℓ : Fin 4 → Λ}
    {x : ℕ → ℝ → physicalSite q z₀ w}

variable [MeasurableSpace L] {B₀ : SpinKinematics Z₀.action}
    {R₀ : SpinSlots 1 5 →ₗ[ℂ] V} {encode : Hook.S → τ}

theorem wilson_transport {X Y : ℝ → ℝ → Op H} {p : Bool}
    (data : wilsonData P₀ q p X) (eq : ∀ t d, 0 < d → Y t d = X t d) :
    wilsonData P₀ q p Y := by
  refine ⟨wilson_bound data.1 (fun t _ K hk => (congrArg norm
    (eq t K (zero_lt_one.trans_le hk))).le),?_,?_⟩
  · intro d hd
    simp_rw [fun t => eq t d hd]
    exact data.2.1 d hd
  intro t ht
  obtain ⟨A,hA,h⟩ := data.2.2 t ht
  exact ⟨A,fun d hd => (eq t d hd).trans (hA d hd),h⟩

theorem wilson_limits (same : q.physical = Z₀.fields.susy)
    (loc : (resolved P₀).Local g₀ q.positive hookTests)
    (M₀ : SpinMultiplet C₀ B₀ R₀) (tens : M₀.tensorFields)
    (law : B₀.chargeLaw) (cap : CapLift Z₀.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (hn : C₀.normalizedUnit one)
    (invar : ∀ r, M₀.act r φ = φ) (tst : splitTests C₀ encode)
    (D : GradedLabels M₀ P₀ q encode)
    (hz : det z₀ (perp z₀) = 1) (hw : ‖w‖ = 1) (h₀ : w 0 = 0) :
    wilsonData (resolved P₀) q true (wilsonN C₀ φ z₀ w) ∧
    wilsonData (resolved P₀) q false (wilsonM C₀ R₀ φ z₀ w) ∧
    ∀ t d, 0 < d → Tendsto (fun a => radialN C₀ φ z₀ w d t (wilsonPath w a))
      (𝓝[>] (0:ℝ)) (𝓝 (wilsonN C₀ φ z₀ w t d)) := by
  let v := C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum
  have test := D.probe_fields same tst tens scalar hn v hz w
  have hx := compact_components (F := resolved P₀) (q := q)
    (same_rotations same (rotations M₀ tens)) test
  obtain ⟨hs,ha,he,hb⟩ := D.probe_parity φ one v z₀ w
  obtain ⟨hn',hm'⟩ := wilson_inward loc h₀ hw hx hs ha he hb
  have lim (t d : ℝ) (hd : 0 < d) :=
    radial_products (P₀ := P₀) q same loc M₀ tens law cap scalar k hn invar tst D rfl hz hx
      hw h₀ d hd t (wilson_path w) (wilson_positive h₀)
  refine ⟨wilson_transport _ hn' (fun t d hd => (lim t d hd).1.limUnder_eq),
    wilson_transport _ hm' (fun t d hd => (lim t d hd).2.limUnder_eq),fun t d hd => ?_⟩
  rw [wilsonN,(lim t d hd).1.limUnder_eq]
  exact (lim t d hd).1

theorem wilson_columns (same : q.physical = Z₀.fields.susy)
    (loc : (resolved P₀).Local g₀ q.positive hookTests)
    (M₀ : SpinMultiplet C₀ B₀ R₀) (tens : M₀.tensorFields)
    (law : B₀.chargeLaw) (cap : CapLift Z₀.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (hn : C₀.normalizedUnit one)
    (invar : ∀ r, M₀.act r φ = φ) (tst : splitTests C₀ encode)
    (D : GradedLabels M₀ P₀ q encode)
    (hz : det z₀ (perp z₀) = 1) (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (t d : ℝ) (hd : 0 < d) :
    wilsonN C₀ φ z₀ w t d = z₀.1 • wilsonN C₀ φ (1,0) w t d +
      z₀.2 • wilsonN C₀ φ (0,1) w t d := by
  have lim (z : Z) (h : det z (perp z) = 1) :=
    (wilson_limits (P₀ := P₀) q same loc M₀ tens law cap scalar k hn invar tst D
      h hw h₀).2.2 t d hd
  have h₁ := lim (1,0) (by simp [det,perp])
  have h₂ := lim (0,1) (by simp [det,perp])
  refine tendsto_nhds_unique (lim z₀ hz)
    (((h₁.const_smul z₀.1).add (h₂.const_smul z₀.2)).congr' ?_)
  filter_upwards [wilson_positive h₀] with a ha
  exact (wilson_radial C₀ φ w d t z₀ ha).symm

#print axioms XuGap.EnergyUnits.wilson_transport
#print axioms XuGap.EnergyUnits.wilson_limits
#print axioms XuGap.EnergyUnits.wilson_columns

end EnergyUnits
end XuGap
