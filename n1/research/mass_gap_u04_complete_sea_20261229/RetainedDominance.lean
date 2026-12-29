import XuGap.RetainedAverage
import XuGap.RetainedOriginal

/-!
# Dominating the full coefficient on a fixed event

The maps to links, output rows and single inputs may all depend
on the same history. The scalar density has only to be positive
on its support and vanish off the admitted links.
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem event_bound (j : List J) (F : Ω → List J → ℝ) (r : Ω → ℝ)
    (h : ∀ a, Integrable (fun w => F w a) μ) (s : ∀ w a, 0 ≤ F w a)
    (hr : AEStronglyMeasurable r μ) (pr : ∀ w, 0 ≤ r w)
    (b : ∀ w, r w ≤ splitSum j (F w)) :
    Integrable r μ ∧ (∫ w, r w ∂μ) ≤ splitSum j (fun a => ∫ w, F w a ∂μ) := by
  obtain ⟨hp,ep⟩ := split_average j F h s
  have hr' := hp.mono' hr (Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pr w)]
    exact b w)
  exact ⟨hr',(integral_mono hr' hp b).trans ep⟩

variable {n : ℕ} [NeZero n] (U : Ω → Config n) (g : Ω → ℝ)
    (l : Ω → List (Line n)) (x : Ω → J → Line n) (m : ℝ)

def ticket (w : Ω) (a : List J) :=
  g w * complete (U w) m (chargeBasis n) (l w) (a.map (x w))

def reading (W : Ω → Ket (Slot n)) (j : List J) (w : Ω) :=
  g w * √(mixed (W w) (l w) (j.map (x w)) 1)

variable {m} {β : ℝ} (e : Even n) (h : 0 ≤ m) (hg : ∀ w, 0 ≤ g w)
    (supp : ∀ w, g w ≠ 0 → gaugeDensity β (U w) ≠ 0)

include e h hg supp

omit [MeasurableSpace Ω] in
theorem ticket_sign (w : Ω) (a : List J) : 0 ≤ ticket U g l x m w a := by
  by_cases t : g w = 0
  · simp only [ticket,t,zero_mul,le_refl]
  exact mul_nonneg (hg _) (complete_nonneg _ _ _ e (supp w t) h)

omit e h supp [MeasurableSpace Ω] in
theorem ticket_pointwise (W : Ω → Ket (Slot n)) (j : List J)
    (hw : ∀ w, g w ≠ 0 → √(mixed (W w) (l w) (j.map (x w)) 1) ≤
      splitSum (j.map (x w)) (complete (U w) m (chargeBasis n) (l w))) (w : Ω) :
    reading g l x W j w ≤ splitSum j (ticket U g l x m w) := by
  by_cases t : g w = 0
  · rw [reading,t,zero_mul]
    exact split_nonneg _ _
  have b := mul_le_mul_of_nonneg_left (hw w t) (hg w)
  rw [splitSum,assign_map] at b
  exact b.trans_eq (split_scale j _ (hg w)
    (fun a => complete (U w) m (chargeBasis n) (l w) (a.map (x w)))).symm

#print axioms XuGap.OriginalMeasure.Occupied.Mass.event_bound
#print axioms XuGap.OriginalMeasure.Occupied.Mass.ticket
#print axioms XuGap.OriginalMeasure.Occupied.Mass.reading
#print axioms XuGap.OriginalMeasure.Occupied.Mass.ticket_sign
#print axioms XuGap.OriginalMeasure.Occupied.Mass.ticket_pointwise

end XuGap.OriginalMeasure.Occupied.Mass
