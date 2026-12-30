import XuGap.ForwardAverage
import XuGap.ForwardFlagged

/-!
# A sharp one-sided budget for forgetting coordinates of a history
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRawBoundedRead944
open XuGap.OriginalCompleteRawJointMeasure851
namespace XuGap.Forward

variable {S X Y : Type} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {p : S → X} {E : Set X} {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ} {F : Measure S → Measure Y} {L : Measure X → Measure Y}

theorem Suffix.one_side (hf : Suffix F) (hl : Suffix L)
    (hp : Measurable p) (he : MeasurableSet E)
    (h : ∀ s, p s ∉ E → F (Measure.dirac s) = L (Measure.dirac (p s)))
    (hd : DualBound (μ.map p) (ν.map p) ε) :
    DualBound (F μ) (F ν) (ε + 2 * (ν.map p).real E) := by
  intro f M hm hg hg'
  obtain ⟨g,hg1,hg2,h1⟩ := hf.reduce f M hg hg'
  obtain ⟨v,hv1,hv2,h2⟩ := hl.reduce f M hg hg'
  have h3 : ∀ s, p s ∉ E → g s = v (p s) := by
    intro s hs
    have h4 := h1 (Measure.dirac s) inferInstance
    rw [h s hs,h2 _ inferInstance,integral_dirac' _ _ hv1.stronglyMeasurable,
      integral_dirac' _ _ hg1.stronglyMeasurable] at h4
    exact h4.symm
  obtain ⟨w,hw,hw',h4,h5⟩ := extend_good μ hp he hg1 hg2 hv1 hv2 hm h3
  have ha := hd w M hm hw hw'
  have hb := h5 ν inferInstance
  rw [h1 μ inferInstance,h1 ν inferInstance,h4,mul_add]
  rw [← dist_eq_norm] at ha hb ⊢
  rw [dist_comm] at hb
  exact (dist_triangle _ _ _).trans (add_le_add ha hb)

variable {n m : ℕ} {O O' A B T K : Type}
    [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    {D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y}
    {D' : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) X O' y}

theorem Policy.budget (P : Policy D) (P' : Policy D') (hp : Measurable p)
    (he : MeasurableSet E) (h : ∀ s, p s ∉ E → conditional D s = conditional D' (p s))
    (hd : DualBound (μ.map p) (ν.map p) ε) :
    DualBound ((rawStep D μ).map (Prod.map p id)) ((rawStep D ν).map (Prod.map p id))
      (ε + 2 * (ν.map p).real E) := by
  have hq : Measurable (Prod.map p (id : WholeSample m A B T K → _)) :=
    (hp.comp measurable_fst).prodMk measurable_snd
  exact (P.suffix.follow (suffix_map hq)).one_side P'.suffix hp he
    (fun s hs => P.point_agree P' hp s (h s hs)) hd

#print axioms XuGap.Forward.Suffix.one_side
#print axioms XuGap.Forward.Policy.budget

end XuGap.Forward
