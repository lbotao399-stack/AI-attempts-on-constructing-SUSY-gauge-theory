-- SPDX-License-Identifier: Apache-2.0
import YM.Phase.Unique

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open MeasureTheory OS OS.Ground OS.Cluster Word
open scoped InnerProductSpace

variable {G : Gauge} {L : Register G} {S : Table L} {V : Chamber S timeAxis}
    (P : Spread V) {R : P.Resolution}

/-- The vacuum representation on the mixed ground space gives the full
    polarized L² pairing of characters of the compressed operators. -/
theorem character_ground_pairing (h : R.Out) (x y : P.algebra) :
    (∫ i, star (R.character i x) * R.character i y ∂R.μ) =
      inner ℂ (x.val V.omega0) (y.val V.omega0) := by
  have hp := h.ground (star x * y)
  simp only [map_mul, map_star] at hp
  exact hp.trans (ContinuousLinearMap.adjoint_inner_right x.val V.omega0 (y.val V.omega0))

/-- Products of the phase one-word expectations measure exactly the
    ground-projected pairing of the original mixed positive-time words. -/
theorem phase_word_ground_pairing (h : R.Out) (hs : Steady V) {T : R.X → Table L}
    (ht : ∀ i, R.receives (T i) i) (v w : Future L timeAxis) :
    (∫ i, star ((T i).expect v.val) * (T i).expect w.val ∂R.μ) =
      inner ℂ (amplitude V v) (amplitude V w) := by
  have hv i := track P v.val v.property.1 i (ht i)
  have hw i := track P w.val w.property.1 i (ht i)
  simp_rw [hv, hw]
  simpa only [amplitude, almost P hs] using
    (character_ground_pairing P h (M P v.val v.property.1) (M P w.val w.property.1))

end YM.OctoberReview

#print axioms YM.OctoberReview.character_ground_pairing
#print axioms YM.OctoberReview.phase_word_ground_pairing
