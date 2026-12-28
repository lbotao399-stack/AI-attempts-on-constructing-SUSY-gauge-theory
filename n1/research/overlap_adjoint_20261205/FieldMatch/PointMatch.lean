import ResolvedPoints
import CutPowers
import XuGap.OriginBar
import LocalBounds.SiteWeights

/-!
# Same smooth point form, including after boosts

Use arbitrary smooth vectors for the comparison of regular forms.
The action of a compact test sees that extension on both sides.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {p : Bool} {w : V} {a : Λ}

theorem full_point (test : compactMatch q C p w a) (par : SingleParity F p w)
    (x y : J.resolution.smooth) : (P.point a).regular.form x y = C.point w x y := by
  have h : C.point w x y = (Z.fields.form (C.label p w)).read 0 x y := by
    cases p
    · exact C.even_entry par x y
    · exact C.odd_entry par x y
  rw [h]
  let k := fun t => (P.point a).regular.form (m.move t x) (m.move t y)
  have hk : Continuous k := (P.point a).regular_continuous m x y
  refine OriginValue.eq (u := fun f => ⟪x,C.readTest p f w y⟫_ℂ)
    ⟨fun t => k (coordinates t),hk.comp coordinates.continuous,?_,?_⟩
    (C.part_value x y p w) (fun _ _ => rfl)
  · have atZero (v : J.resolution.smooth) : m.move 0 v = v := by
      apply Subtype.ext
      change m.U 0 v = (v:H)
      rw [m.zero]
      rfl
    change k (coordinates 0) = _
    unfold k
    rw [map_zero,atZero,atZero]
  intro f hf
  change (∫ t, f t * k (coordinates t)) = ⟪x,C.readTest p f w y⟫_ℂ
  rw [test f hf,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,inner_smul_right,
    weak_compact q,weak_compact q]
  exact parts_integral f hf k hk

theorem point_weight {T : SL2 → H ≃ₗᵢ[ℂ] H} {n : Spatial} {j : ℝ}
    (test : compactMatch q C p w a) (par : SingleParity F p w)
    (law : ∀ e ∈ Ioc (0:ℝ) 1, ∀ x y x' y' : J.resolution.smooth,
      T (Compose.spinBoost n e) x = (x':H) → T (Compose.spinBoost n e) y = (y':H) →
      C.point w x y = packetWeight j e * C.point w x' y') :
    spinWeight T n j ((resolved P).point a) := by
  intro e he x y x' y' hx hy
  change (P.point a).regular.form x y = packetWeight j e * (P.point a).regular.form x' y'
  rw [full_point q test par,full_point q test par]
  exact law e he x y x' y' hx hy

#print axioms XuGap.EnergyUnits.full_point
#print axioms XuGap.EnergyUnits.point_weight
end EnergyUnits
end XuGap
