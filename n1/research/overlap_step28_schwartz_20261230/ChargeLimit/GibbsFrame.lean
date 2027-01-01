import ChargeLimit.GibbsFibre

/-! Uniform two-sided comparisons on the actual Haar slice, centered at a true global maximizer. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

variable {L : Bounds c} {T : Control L} (Z : Control.Zone T)
  {K : Force.Collar c} (hb : Optimum.Large K β) (hs : |4/β| ≤ L.radius)
include hb hs

theorem pinned (h : linkSq chord V < Z.radius) :
    ∃ G, Pinned β L.valid V (1/(4*T.constant)) (Z.scale/4) Z.b G := by
  let Q := weighted L hb hs
  let R := Control.point Q V
  let G := TreeHaar.read R
  have hv := Z.low h
  have hm : Optimum.Maximizes β c V R := T.maximizes hb hs hv
  have he : fill V G = R := closed R (T.fixed Q hv) hm.1
  have hp : wilsonWeight β c R = peak β L.valid V := hm.value L.valid
  have hw : 0 < wilsonWeight β c R := T.hot hb hs hv
  refine ⟨G,⟨by rw [weight,he,hp],hp ▸ hw,?_,?_⟩⟩
  · intro F
    have hd := T.gaussian hb hs hv (TreeHaar.product V F)
    rw [(TreeHaar.fixed V F).reduce_eq] at hd
    have hi : distance (fill V F) R = distSq F G := by rw [← he,exact_distance]
    rw [← hp,← hi,show -(1/(4*T.constant))*β = -(β/(4*T.constant)) by ring]
    exact hd
  intro F hf
  have hu := Z.nearby Q h (TreeHaar.product V F) (TreeHaar.fixed V F)
    (fun e => by rw [← show fill V G = Control.point Q V from he]; exact full hf Z.pos V e)
  have hk : Tree.rate β c (fill V F) - Tree.rate β c R ≤ Z.scale * distance (fill V F) R := hu.2
  have hi : distance (fill V F) R = distSq F G := by rw [← he,exact_distance]
  rw [Tree.rate,Tree.rate,hi] at hk
  rw [← hp,← neg_mul]
  apply lower_exp hb.positive (show 0 < weight β c V F from hu.1) hw
  unfold weight
  linarith

end ChargeLimit.Gibbs
