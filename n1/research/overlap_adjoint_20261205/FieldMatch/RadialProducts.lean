import RadialProbes

/-! # Both radial forms from the same positive-time ordered products -/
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

def radialN (C : MultipletChart Z₀ F) (φ : V) (z : Z) (w : Momentum) (d t : ℝ)
    (u : Momentum) :=
  halfDistance (-t) • site_N F (sep_order C (ordered_coordinates t u) d) φ (components (bar z)) w

def radialM (C : MultipletChart Z₀ F) (R : SpinSlots 1 5 →ₗ[ℂ] V) (φ : V) (z : Z)
    (w : Momentum) (d t : ℝ) (u : Momentum) :=
  halfDistance (-t) • site_M F (sep_order C (ordered_coordinates t u) d) φ (components (bar z))
    (components (perp z)) (R (dottedQuartic (components (bar z)))) w

theorem radial_products (same : q.physical = Z₀.fields.susy)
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
    Tendsto (fun i => radialN C₀ φ z₀ w d t (u i)) p (𝓝 (inwardN x d t)) ∧
    Tendsto (fun i => radialM C₀ R₀ φ z₀ w d t (u i)) p (𝓝 (inwardM x d t)) := by
  have h := radial_probe (P₀ := P₀) q same loc M₀ tens law cap scalar k hn invar tst D hv hz hx
    hw h₀ d hd t hu ht
  unfold radialN radialM site_N site_M
  rw [columns_bar]
  exact ⟨((h 6).sub (h 7)).const_smul (halfDistance (-t)),
    (((h 0).sub (h 1)).add ((h 2).add (h 3))).const_smul (halfDistance (-t))⟩

#print axioms XuGap.EnergyUnits.radial_products

end EnergyUnits
end XuGap
