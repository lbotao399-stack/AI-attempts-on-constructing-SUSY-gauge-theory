import EdgeEquator
import GeneratedProbes

/-! # Spatial boundary values for the resolved canonical probes -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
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

theorem edge_probe (same : q.physical = Z₀.fields.susy)
    (loc : (resolved P₀).Local g₀ q.positive hookTests)
    (M₀ : SpinMultiplet C₀ B₀ R₀) (tens : M₀.tensorFields)
    (law : B₀.chargeLaw) (cap : CapLift Z₀.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (hn : C₀.normalizedUnit one)
    (invar : ∀ r, M₀.act r φ = φ) (tst : splitTests C₀ encode)
    (D : GradedLabels M₀ P₀ q encode)
    (hv : C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum = v)
    (hz : det z₀ (perp z₀) = 1)
    (hx : siteComponents (resolved P₀) (D.probes φ one v z₀ w) v x)
    (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    (d : ℝ) (hd : 0 < d) (t : ℝ) {α : Type} {p : Filter α} {u : α → Momentum}
    (hu : Tendsto u p (𝓝 w)) (ht : ∀ᶠ i in p, 0 < u i 0) :
    Tendsto (fun i => cap_product C₀ φ z₀ d t (u i)) p (𝓝 (inwardU x d t)) := by
  have actual := D.probe_fields same tst tens scalar hn v hz w
  obtain ⟨m₀',m₁,_⟩ := four_matches M₀ (P := resolved P₀) q same tst tens scalar hn actual
  have low := strict_line M₀ law cap scalar k hn (D.scalar_even invar) hv z₀ w
  apply edge_cap (P₀ := resolved P₀) q same hd loc hx hw h₀
    (D.probe_parity φ one v z₀ w).1 _ _ t hu ht
  · intro e he
    rw [band_match (P := resolved P₀) q same m₀' low.scalar.parity.1 he,
      map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,C₀.unit_band k hn e,
      (heat_shared P₀ q same).1 e he.le,sub_add_cancel]
  exact fun _ he => band_match (P := resolved P₀) q same m₁ low.current.parity.1 he

#print axioms XuGap.EnergyUnits.edge_probe

end EnergyUnits
end XuGap
