import RadialSlots
import EdgeProbes

/-! # The four actual labels identify all eight operator limits -/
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

def radialField (F : PointMultiplet Z₀.fields.susy V τ) (R : SpinSlots 1 5 →ₗ[ℂ] V)
    (φ : V) (z : Z) (w : Momentum) : Fin 4 → V :=
  ![φ,F.rayCurrent (components (bar z)), F.oneForm w (components z),
    F.movingPrimitive w (components (bar z)) (components (perp z))
      (R (dottedQuartic (components (bar z))))]

theorem radial_blocks (same : q.physical = Z₀.fields.susy)
    (M₀ : SpinMultiplet C₀ B₀ R₀) (tens : M₀.tensorFields)
    (law : B₀.chargeLaw) (cap : CapLift Z₀.action)
    (scalar : PointScalar F φ) (k : ScalarIdentity F one) (hn : C₀.normalizedUnit one)
    (invar : ∀ r, M₀.act r φ = φ) (tst : splitTests C₀ encode)
    (D : GradedLabels M₀ P₀ q encode)
    (hv : C₀.point φ Z₀.fields.vacuum Z₀.fields.vacuum = v)
    (hz : det z₀ (perp z₀) = 1) (w : Momentum) (i : Fin 4)
    (e : ℝ) (he : 0 < e) :
    ((resolved P₀).point (D.probes φ one v z₀ w i)).block e + radialVacuum v i • s.P e =
      C₀.full (radialField F R₀ φ z₀ w i) e := by
  have actual := D.probe_fields same tst tens scalar hn v hz w
  obtain ⟨m₀',m₁,m₂,m₃⟩ := four_matches M₀ (P := resolved P₀) q same tst tens scalar hn actual
  have low := strict_line M₀ law cap scalar k hn (D.scalar_even invar) hv z₀ w
  have rest {i : Fin 4} {a : V} (hi : i ≠ 0)
      (h : ((resolved P₀).point (D.probes φ one v z₀ w i)).block e = C₀.full a e) :
      ((resolved P₀).point (D.probes φ one v z₀ w i)).block e + radialVacuum v i • s.P e =
        C₀.full a e := by rw [radialVacuum, if_neg hi,zero_smul,add_zero,h]
  fin_cases i
  · change ((resolved P₀).point (D.probes φ one v z₀ w 0)).block e + v • s.P e = C₀.full φ e
    rw [band_match (P := resolved P₀) q same m₀' low.scalar.parity.1 he,
      map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,C₀.unit_band k hn e,
      (heat_shared P₀ q same).1 e he.le,sub_add_cancel]
  · exact rest (i := 1) (by decide) (band_match (P := resolved P₀) q same m₁ low.current.parity.1 he)
  · exact rest (i := 2) (by decide) (band_match (P := resolved P₀) q same m₂ low.velocity.parity.1 he)
  exact rest (i := 3) (by decide) (band_match (P := resolved P₀) q same m₃ low.primitive.parity.1 he)

theorem radial_probe (same : q.physical = Z₀.fields.susy)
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
    (hu : Tendsto u p (𝓝 w)) (ht : ∀ᶠ i in p, 0 < u i 0) (j : Fin 8) :
    let V := radialField F R₀ φ z₀ w
    Tendsto (fun i => sep_order C₀ (ordered_coordinates t (u i)) d
      (V (siteTag j false)) (V (siteTag j true))) p (𝓝 (inwardWord x d j t)) := by
  dsimp only
  have hr := radial_word (P₀ := resolved P₀) (x := x) (ℓ := D.probes φ one v z₀ w)
    (v := v) (z₀ := z₀) (w := w) q hx h₀ j d t
  rw [← hr]
  have a := radial_blocks q same M₀ tens law cap scalar k hn invar tst D hv hz w
  refine radial_ray (P₀ := resolved P₀) (a := D.probes φ one v z₀ w (siteTag j false))
    (b := D.probes φ one v z₀ w (siteTag j true)) q same hd loc ?_ (a (siteTag j false))
    (a (siteTag j true)) hw h₀ t hu ht
  have h : (resolved P₀).parity (D.probes φ one v z₀ w 0) = false :=
    (D.probe_parity φ one v z₀ w).1
  by_cases a₀ : siteTag j false = 0
  · left
    rw [a₀,h]
    rfl
  by_cases b₀ : siteTag j true = 0
  · left
    rw [b₀,h]
    simp [gradePhase]
  right
  exact ⟨if_neg a₀,if_neg b₀⟩

#print axioms XuGap.EnergyUnits.radial_blocks
#print axioms XuGap.EnergyUnits.radial_probe

end EnergyUnits
end XuGap
