import EdgeLocal

/-! # Operator norm trace of both orders at an arbitrary spacelike pair -/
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

open Continuum (Point basis hookTests space)
variable {m₀ : Motion s} {α : Type} {p : Filter α} {Λ : Type*} {P₀ : PointFamily m₀ Λ}
    (g₀ : Generators m₀) (pos : ∀ u : J.resolution.smooth, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    {x y : Spacetime} {a b : Λ}

def edgeBlock (m₀ : Motion s) (A : Point s) (v : ℂ) (x : Spacetime) (e : ℝ) :=
  (m₀.tr e).orbit (A.block e) x + v • s.P e

def edgeInterior (m₀ : Motion s) (A B : Point s) (v w : ℂ) (x y : Spacetime) (d t : ℝ) :=
  limUnder atTop (fun i : ℕ =>
    edgeStage J d (edgeBlock m₀ A v x i) (edgeBlock m₀ B w y i) t)

def edgeSpatial (A B : Point s) (v w : ℂ) (x y : Spacetime) (d : ℝ) :=
  limUnder atTop (fun j => cutAt s d
    (edgeSite g₀ pos A v x j * edgeSite g₀ pos B w y j))

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)

theorem edgeInterior_limit (A B : Point s) (v w : ℂ) (x y : Spacetime) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i : ℕ => edgeStage J d (edgeBlock m₀ A v x i) (edgeBlock m₀ B w y i) t)
      atTop (𝓝 (edgeInterior m₀ A B v w x y d t)) ∧
    Tendsto (fun j => edgeProduct hc hd (edgeSite g₀ pos A v x j)
      (edgeSite g₀ pos B w y j) t) atTop (𝓝 (edgeInterior m₀ A B v w x y d t)) := by
  obtain ⟨u,hu,h⟩ := edge_positive hc hd (A := edgeBlock m₀ A v x) (B := edgeBlock m₀ B w y)
    (edgeSite_growth g₀ pos A v x) (edgeSite_growth g₀ pos B w y)
    (fun _ he => edgeSite_cut g₀ pos A he v tendsto_const_nhds tendsto_id)
    (fun _ he => edgeSite_cut g₀ pos B he w tendsto_const_nhds tendsto_id) ht
  rw [edgeInterior,h.limUnder_eq]
  exact ⟨h,hu⟩

include hc hd in
theorem edge_spacelike (ht : heatTime m₀ J) (hG : IsTranslationGenerator J 0 G)
    (loc : P₀.Local g₀ pos hookTests) (hp : gradePhase (P₀.parity a) (P₀.parity b) = 1)
    (v w : ℂ) {u u' : α → Spacetime} (hu : Tendsto u p (𝓝 x)) (hv : Tendsto u' p (𝓝 y))
    (sep : |x 0-y 0| < ‖space x-space y‖) {t : α → ℝ} (h0 : Tendsto t p (𝓝 0))
    (hpos : ∀ᶠ i in p, 0 < t i) :
    Tendsto (fun i => edgeInterior m₀ (P₀.point a) (P₀.point b) v w (u i) (u' i) d (t i))
      p (𝓝 (edgeSpatial g₀ pos (P₀.point a) (P₀.point b) v w x y d)) := by
  let r := (‖space x-space y‖ - |x 0-y 0|) / 16
  have hr : 0 < r := by unfold r; linarith
  have hsep : 8*r + |x 0-y 0| < ‖space x-space y‖ := by unfold r; linarith
  have hx : Tendsto (fun i : α × ℕ => u i.1) (p ×ˢ atTop) (𝓝 x) := hu.comp tendsto_fst
  have hy : Tendsto (fun i : α × ℕ => u' i.1) (p ×ˢ atTop) (𝓝 y) := hv.comp tendsto_fst
  have h₁ := edgeSite_single g₀ pos (P₀.point a) v hx tendsto_snd
  have h₂ := edgeSite_single g₀ pos (P₀.point b) w hy tendsto_snd
  have h₃ := edge_local g₀ pos loc hp v w hr
    (u := fun _ : ℕ => x) (u' := fun _ : ℕ => y) (Eventually.of_forall fun _ => hsep)
    (tendsto_id (x := atTop))
  have h₄ := edge_local g₀ pos loc hp v w hr (edge_separation hx hy hsep) tendsto_snd
  have h₅ := edge_field_limit hc hd ht hG h₁ h₂ hr h₃ h₄ (h0.comp (tendsto_fst (g := (atTop : Filter ℕ))))
  refine edge_remove_inner (F := fun i j =>
    edgeProduct hc hd (edgeSite g₀ pos (P₀.point a) v (u i) j)
      (edgeSite g₀ pos (P₀.point b) w (u' i) j) (t i)) h₅ ?_
  filter_upwards [hpos] with i hi
  exact (edgeInterior_limit g₀ pos hc hd (P₀.point a) (P₀.point b) v w _ _ hi).2

#print axioms XuGap.EnergyUnits.edgeInterior_limit
#print axioms XuGap.EnergyUnits.edge_spacelike

end EnergyUnits
end XuGap
