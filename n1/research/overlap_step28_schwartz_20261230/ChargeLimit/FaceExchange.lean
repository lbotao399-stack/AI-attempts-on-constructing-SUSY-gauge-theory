import ChargeLimit.LayerShift
import ChargeLimit.SplitAdjacent
import ChargeLimit.PatchLimit

/-! Real locality persists when all gaps except one have positive
height. Use the real translation formula at height one and take
product bumps, with the two adjacent positions interchanged. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction Physical Tubes
variable {k : ℕ} {D : Data} {i j : Fin k} {l : Fin k → Paper.Field}
  {f : Fin k → Test} {x : Points k} {θ : ℝ}

theorem face_exchange (hd : Envelope D) (h : Exchange D.moment) (hij : i.val+1=j.val)
    (l : Fin k → Paper.Field) (hc : ∀ a, HasCompactSupport (⇑(f a)))
    (hs : Spacelike (f i) (f j)) :
    partialMoment D l f j 1 = phase (l i) (l j) *
      partialMoment D (l ∘ Equiv.swap i j) (f ∘ Equiv.swap i j) j 1 := by
  rw [partial_integral hd,partial_integral hd,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [exchange_tuple h hij l (moveDates j u f) (fun a => advance_compact _ (hc a))
    (moveDates_pair hij u hs),moveDates_swap hij]
  ring

theorem jost_exchange (hd : Envelope D) (h : Exchange D.moment) (hij : i.val+1=j.val)
    (ha : FixedOrder D l θ) (hb : FixedOrder D (l ∘ Equiv.swap i j) (-θ))
    (hx : x ∈ Wedge.region k true)
    (hl : tied j 1 0 x ∈ window θ id)
    (hr : tied j 1 0 x ∈ window (-θ) (Equiv.swap i j)) :
    along D l θ id (tied j 1 0 x) = phase (l i) (l j) *
      along D (l ∘ Equiv.swap i j) (-θ) (Equiv.swap i j) (tied j 1 0 x) := by
  let σ := Equiv.swap i j
  have hp : tied j 1 0 (x ∘ σ) ∈ window (-θ) id := by
    rw [← tied_swap hij]
    exact hr
  have h1 := angle_point (x:=x) hd ha j (Equiv.refl _) hl
  have h2 := (angle_point (x:=x) hd hb j σ hp).const_mul (phase (l i) (l j))
  rw [along,along,tied_swap hij]
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [Wedge.probes_apart hx] with n hn
  exact face_exchange hd h hij l (probes_compact x n) (hn i j (by omega))

end ChargeLimit.Rotation
