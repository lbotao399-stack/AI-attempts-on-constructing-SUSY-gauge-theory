import GradedLimit
import EdgeSpacelike

/-! # The spacelike operator limit for both grades without a boundary postulate -/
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

open Continuum (Point basis hookTests space)
variable {m₀ : Motion s} {α : Type} {p : Filter α} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (g₀ : Generators m₀) (pos : ∀ u : J.resolution.smooth, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    {x y : Spacetime} {a b : Λ}

theorem graded_sites (loc : P₀.Local g₀ pos hookTests)
    (hr : 0 < r) {u u' : α → Spacetime} {j : α → ℕ}
    (sep : ∀ᶠ i in p, 8*r + |u i 0 - u' i 0| < ‖space (u i) - space (u' i)‖)
    (hj : Tendsto j p atTop) :
    ∀ᶠ i in p, gradedExchange m₀ (gradePhase (P₀.parity a) (P₀.parity b)) (2*r)
      (edgeSite g₀ pos (P₀.point a) 0 (u i) (j i))
      (edgeSite g₀ pos (P₀.point b) 0 (u' i) (j i)) := by
  filter_upwards [sep,hj.eventually (edge_inside hr)] with i hi h
  intro t ht
  have hL : LinePoly P₀ g₀ pos (diamond (u i) (4*r)) (P₀.parity a)
      (siteRead g₀ pos (P₀.point a) (j i) (u i + t • basis 0)) :=
    LinePoly.read a _ _ (h (u i) t ht.le)
  have hR : LinePoly P₀ g₀ pos (diamond (u' i) (4*r)) (P₀.parity b)
      (siteRead g₀ pos (P₀.point b) (j i) (u' i)) := by
    apply LinePoly.read
    simpa only [zero_smul,add_zero] using h (u' i) 0 (by rw [abs_zero]; positivity)
  have hc := poly_local g₀ pos loc (diamond_open _ _) (diamond_open _ _)
    (diamonds_spacelike (by linarith)) hL hR
  simp only [edgeSite,zero_smul,add_zero,heat_site_translate]
  exact hc

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)

include hc hd in
theorem graded_spacelike (ht : heatTime m₀ J) (hG : IsTranslationGenerator J 0 G)
    (loc : P₀.Local g₀ pos hookTests) {u u' : α → Spacetime} (hu : Tendsto u p (𝓝 x)) (hv : Tendsto u' p (𝓝 y))
    (sep : |x 0-y 0| < ‖space x-space y‖) {t : α → ℝ} (h0 : Tendsto t p (𝓝 0))
    (hpos : ∀ᶠ i in p, 0 < t i) :
    Tendsto (fun i => edgeInterior m₀ (P₀.point a) (P₀.point b) 0 0 (u i) (u' i) d (t i))
      p (𝓝 (edgeSpatial g₀ pos (P₀.point a) (P₀.point b) 0 0 x y d)) := by
  let r := (‖space x-space y‖ - |x 0-y 0|) / 16
  have hr : 0 < r := by unfold r; linarith
  have hsep : 8*r + |x 0-y 0| < ‖space x-space y‖ := by unfold r; linarith
  have hx : Tendsto (fun i : α × ℕ => u i.1) (p ×ˢ atTop) (𝓝 x) := hu.comp tendsto_fst
  have hy : Tendsto (fun i : α × ℕ => u' i.1) (p ×ˢ atTop) (𝓝 y) := hv.comp tendsto_fst
  have h₁ := edgeSite_single g₀ pos (P₀.point a) 0 hx tendsto_snd
  have h₂ := edgeSite_single g₀ pos (P₀.point b) 0 hy tendsto_snd
  have h₃ := graded_sites (a := a) (b := b) g₀ pos loc hr
    (u := fun _ : ℕ => x) (u' := fun _ : ℕ => y) (Eventually.of_forall fun _ => hsep)
    (tendsto_id (x := atTop))
  have h₄ := graded_sites (a := a) (b := b) g₀ pos loc hr (edge_separation hx hy hsep) tendsto_snd
  have hn : ‖gradePhase (P₀.parity a) (P₀.parity b)‖ = 1 := by
    simp [gradePhase]
    split <;> simp
  have h₅ := graded_field_limit hc hd hn ht hG h₁ h₂ hr h₃ h₄ (h0.comp (tendsto_fst (g := (atTop : Filter ℕ))))
  refine edge_remove_inner (F := fun i j =>
    gradedOrder hc hd (gradePhase (P₀.parity a) (P₀.parity b)) (edgeSite g₀ pos (P₀.point a) 0 (u i) j)
      (edgeSite g₀ pos (P₀.point b) 0 (u' i) j) (t i)) h₅ ?_
  filter_upwards [hpos] with i hi
  refine (edgeInterior_limit g₀ pos hc hd (P₀.point a) (P₀.point b) 0 0 _ _ hi).2.congr fun j => ?_
  exact (graded_nonneg hc hd _ _ _ (show 0 ≤ (↑(t i):ℂ).re from hi.le)).symm

#print axioms XuGap.EnergyUnits.graded_sites
#print axioms XuGap.EnergyUnits.graded_spacelike

end EnergyUnits
end XuGap
