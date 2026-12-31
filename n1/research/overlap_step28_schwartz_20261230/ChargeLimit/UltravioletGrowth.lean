import ChargeLimit.UltravioletBlowup
import ChargeLimit.MassCriterion

/-! The optimized absolute bound must diverge along a trajectory
satisfying the short-distance comparison. If a bounded mass window
exists, the two physical row factors at price N must grow in product. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}

theorem separated_growth (hl : L.Scaling) (hs : Free.LatticeShort L)
    (A : ℕ → ℝ) (ha : ∀ᶠ n in atTop, ∀ x, x 0 ≠ x 1 → ‖point L n x‖ ≤ A n) :
    Tendsto A atTop atTop := by
  obtain ⟨g,s,z,hg,hz,h⟩ := hs
  obtain ⟨b,B,δ,hb,_,hδ,he⟩ := separated_sites hl hg hz h
  exact must_grow (R:=fun _ => L) (j:=id) h.scale h.pos hb hδ he A ha

theorem absolute_growth (hl : L.Scaling) (hs : Free.LatticeShort L) :
    Tendsto (MassBound.estimate L pairLabels) atTop atTop :=
  separated_growth hl hs _ (Eventually.of_forall fun n x _ =>
    MassBound.labels (L.β n) hl.cutoff (L.Z n) _ x)

theorem row_growth (hl : L.Scaling) (hs : Free.LatticeShort L) (hw : MassBound.HasWindow L) :
    Tendsto (fun n => MassBound.bill (L.N n:ℝ) (L.Z n) pairLabels) atTop atTop := by
  obtain ⟨d,hd,he⟩ := MassBound.sufficient hl hw pairLabels
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [he,(absolute_growth hl hs).eventually (eventually_ge_atTop (d*M))]
    with n hn hM
  exact le_of_mul_le_mul_left (hM.trans hn) (zero_lt_one.trans_le hd)

end ChargeLimit.Ultraviolet
