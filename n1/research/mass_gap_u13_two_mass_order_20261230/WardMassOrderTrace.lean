import XuGap.WardMassOrderHeight

/-!
# One continuous trace, with the same center on the two samples
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
open XuGap.WardResolvent
namespace XuGap.WardMassOrder

variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) {v : ℝ}

def origin (U : Config n) := WardGram.levels (WardGram.kernel U 0)
def score (v h : ℝ) (U : Config n) := h * force 0 (probe v) U

theorem score_cont (h : ℝ) (hv : 0 < v) (hv' : v < 1) :
    Continuous (score (n := n) v h) :=
  continuous_const.mul (force_cont _ _ (probe_pos hv hv'))

theorem score_neg (v h : ℝ) : score v (-h) U = -score v h U :=
  neg_mul _ _

theorem spectrum (hu : gaugeDensity β U ≠ 0) :
    (∀ i, 0 ≤ origin U i) ∧ (∀ i, origin U i ≤ 1) :=
  ⟨WardGram.levels_nonneg _,physical_cap β U 0 hu le_rfl zero_le_one⟩

theorem score_eq (h : ℝ) (hv : 0 < v) (hv' : v < 1) (hu : gaugeDensity β U ≠ 0) :
    score v h U = drive (tilt (origin U) v h) := by
  rw [score, force, reading_eq _ _ _ β U hu,drive_tilt]
  have he := response_sum (WardGram.kernel U 0) _ (probe_pos hv hv')
  rw [Fintype.card_fin,exact_mix hv hv'] at he
  exact congrArg (h * ·) he

theorem step_four (e : Even n) (hv : 0 < v) (hv' : v < 1) (h : ℝ)
    (hp : 0 < step v h) (hs : step v h < 1) :
    weight β (step v h) U ^ 4 = weight β v U ^ 4 * row (tilt (origin U) v h) := by
  by_cases hu : gaugeDensity β U = 0
  · simp [weight,density,hu]
  obtain ⟨ha,hb⟩ := spectrum β U hu
  rw [weight_four _ _ e hp hs, weight_four _ _ e hv hv',mul_assoc]
  exact congrArg (gaugeDensity β U ^ 4 * ·) (transport hv ha hb h)

#print axioms XuGap.WardMassOrder.origin
#print axioms XuGap.WardMassOrder.score
#print axioms XuGap.WardMassOrder.score_cont
#print axioms XuGap.WardMassOrder.score_neg
#print axioms XuGap.WardMassOrder.spectrum
#print axioms XuGap.WardMassOrder.score_eq
#print axioms XuGap.WardMassOrder.step_four

end XuGap.WardMassOrder
