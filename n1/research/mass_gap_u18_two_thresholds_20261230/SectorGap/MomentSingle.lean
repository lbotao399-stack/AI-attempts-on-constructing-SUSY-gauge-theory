import SectorGap.GaugeCollar
import SectorGap.ExpSingle
import SectorGap.MomentTest
import SectorGap.Response

/-!
# One deterministic list on the magnetic lift

The order uses the unmarked mass and the total variation of a single
excess density, both at zero gauge parameter. All insertion parameters,
including the antiperiodic contacts, remain the physical ones.
-/

noncomputable section
open MeasureTheory Filter GoT LatticeGap LatticeGap.Xi LatticeDag
open XuGap.ActualFiniteSU2OverlapU01

namespace SectorGap.MomentTest
variable {P : Programme} (X : Auxiliary P)

theorem short_pair (i N : ℕ) (b : ℝ) :
    b * partition X i N ≤ inserted X i N ↔
      b * (Gauge.short (X.size N) (P.tr.β i N)).actual (linkMeasure (X.size N))
        (Gauge.neutral (X.size N)) ≤
        (Gauge.short (X.size N) (P.tr.β i N)).actual (linkMeasure (X.size N))
          (marked X i N) := by
  let d := Gauge.short (X.size N) (P.tr.β i N)
  let k := Real.exp (P.tr.β i N * Gauge.center (X.size N))
  have hk : 0 < k := Real.exp_pos _
  have z : k * d.actual (linkMeasure (X.size N)) (Gauge.neutral (X.size N)) =
      partition X i N :=
    (Gauge.restore (fun _ : Config (X.size N) => (1 : Obs (X.size N))) (P.tr.β i N)).trans
      (Gauge.normalizer (X.size N) (P.tr.β i N))
  have m : k * d.actual (linkMeasure (X.size N)) (marked X i N) = inserted X i N :=
    (Gauge.restore (X.plus i N X.f * X.plus i N X.g) (P.tr.β i N)).trans (exact_pair X i N)
  rw [← z, ← m, mul_left_comm b, mul_le_mul_iff_of_pos_left hk]

def SingleAt (s b : ℝ) (i N : ℕ) : Prop :=
  (Gauge.short (X.size N) (P.tr.β i N)).check (linkMeasure (X.size N))
    (marked X i N) (Gauge.neutral (X.size N)) s b

theorem single_sound {s b : ℝ} (hs : 0 < s) (hb : 0 < b) {i N : ℕ}
    (t : SingleAt X s b i N) : b * partition X i N ≤ inserted X i N :=
  (short_pair X i N b).mpr ((Gauge.short (X.size N) (P.tr.β i N)).check_sound
    (marked_integrable X i N) (Gauge.neutral_integrable _) (Gauge.neutral_zero (X.lattice N))
      hs hb t)

theorem single_complete {s b : ℝ} (hs : 0 < s) (hb : 0 < b) {i N : ℕ}
    (h : (2*b) * partition X i N ≤ inserted X i N) : SingleAt X s b i N :=
  (Gauge.short (X.size N) (P.tr.β i N)).check_complete
    (marked_integrable X i N) (Gauge.neutral_integrable _) (Gauge.neutral_pos (X.lattice N))
    (Gauge.neutral_zero (X.lattice N)) hs hb ((short_pair X i N (2*b)).mp h)

/-- Choose the tilt before the period. The integer order is then
fixed in each box, without any search over tolerances. -/
def Single (s : ℝ) : Prop := ∃ b > 0, Window.Cover (SingleAt X s b)

theorem single_iff {s : ℝ} (hs : 0 < s) : Single X s ↔ Moments X := by
  rw [iff_covered]
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨b,hb,h.mono (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => single_sound X hs hb)⟩
  · rintro ⟨c,hc,h⟩
    refine ⟨c/2,half_pos hc,h.mono (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ t => single_complete X hs (half_pos hc) ?_)⟩
    rwa [mul_div_cancel₀ c (by norm_num : (2 : ℝ) ≠ 0)]

theorem from_response {v : Selection P.R} {V : Label} {δ t : ℝ}
    (h : Response X v V δ t) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ (∫ x, X.f x) = (u:ℂ) ∧ (∫ x, X.g x) = (v:ℂ) ∧
      Window.Cover (fun i N => ∀ s > 0, SingleAt X s (δ * (u*v) / 2) i N) := by
  obtain ⟨hd,_,u,v,hu,hv,eu,ev,w,_⟩ := h
  refine ⟨u,v,hu,hv,eu,ev,w.mono (Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ h s hs => single_complete X hs (by positivity) ?_)⟩
  rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

end SectorGap.MomentTest

#print axioms SectorGap.MomentTest.short_pair
#print axioms SectorGap.MomentTest.single_sound
#print axioms SectorGap.MomentTest.single_complete
#print axioms SectorGap.MomentTest.single_iff
#print axioms SectorGap.MomentTest.from_response
