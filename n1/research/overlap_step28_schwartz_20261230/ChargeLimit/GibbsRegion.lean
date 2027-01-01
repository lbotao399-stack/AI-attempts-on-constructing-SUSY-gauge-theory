import ChargeLimit.GibbsLocal

/-! Choose a uniform cap radius at the stationary fine field for which all entrywise readouts are controlled. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open Force (chord)
open Forest (linkSq)
variable {V : GaugeField N} {U : GaugeField (N*2)}

namespace Control
variable {L : Bounds c} {T : Control L}

structure Zone (T : Control L) where
  b : ℝ
  pos : 0 < b
  small : 2*b ≤ T.fine.width
  J : ℝ
  jp : 0 < J
  bound : ∀ g h : SU2, chord g < 2*b → chord h < 2*b →
    ‖log g - log h‖ ≤ J * ‖g.val-h.val‖

lemma zone (T : Control L) : Nonempty (Zone T) := by
  obtain ⟨b,J,hb,hJ,h⟩ := locally
  let r := min b T.fine.width
  have hr : 0 < r := lt_min hb T.fine.pos
  refine ⟨⟨r/2,half_pos hr,by linarith [show r ≤ T.fine.width from min_le_right _ _],J,hJ,?_⟩⟩
  intro g k hg hk
  have he : r ≤ b := min_le_left _ _
  exact h _ _ (by linarith) (by linarith)

namespace Zone
variable (Z : Zone T) (F : Form L)

def radius := min T.radius (Z.b^2 / T.factor)

lemma radius_pos : 0 < Z.radius := lt_min T.radius_pos (div_pos (pow_pos Z.pos _) T.factor_pos)

lemma low (h : linkSq chord V < Z.radius) : linkSq chord V < T.radius :=
  h.trans_le (min_le_left _ _)

lemma center (h : linkSq chord V < Z.radius) : Inside (point F V) Z.b := by
  apply inside _ Z.pos
  have he := h.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ T.factor_pos,mul_comm] at he
  exact (T.centered F (Z.low h)).trans_lt he

lemma widen (h : Inside U (2*Z.b)) : Inside U T.fine.width :=
  fun e => (h e).trans_le Z.small

lemma neighbor (h : linkSq chord V < Z.radius)
    (hu : ∀ e, ‖(U e).val - (point F V e).val‖ < Z.b) : Inside U (2*Z.b) := by
  intro e
  have he : chord (U e) ≤ ‖(U e).val - (point F V e).val‖ + chord (point F V e) :=
    by
      unfold chord
      simpa only [sub_add_sub_cancel] using
        norm_add_le ((U e).val - (point F V e).val) ((point F V e).val - 1)
  linarith [Z.center F h e,hu e]

end Zone

end Control

end Coordinates

end ChargeLimit.Chart
