import XuGap.ForwardFlagged

/-!
# Turning the read at a held prefix into a bounded Borel function

Identifying a single read on point masses suffices because the
bounded test reduction already holds for every finite input.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.OriginalCompleteRawJointMeasure851
namespace XuGap.Forward

variable {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]

theorem Suffix.formula {F : Measure S → Measure Y} (h : Suffix F)
    {f : Y → ℂ} {M : ℝ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ M)
    {a : S → ℂ} (ha : ∀ s, (∫ y, f y ∂F (Measure.dirac s)) = a s) :
    Measurable a ∧ (∀ x, ‖a x‖ ≤ M) ∧
    ∀ μ, IsFiniteMeasure μ → (∫ y, f y ∂F μ) = ∫ x, a x ∂μ := by
  obtain ⟨g,hg,hg',hgμ⟩ := h.reduce f M hf hb
  have he : g = a := by
    funext s
    have hi := hgμ (Measure.dirac s) inferInstance
    rw [ha,integral_dirac' _ _ hg.stronglyMeasurable] at hi
    exact hi.symm
  rw [← he]
  exact ⟨hg,hg',hgμ⟩

variable {n m : ℕ} {O : Type} {A B T K : Type}
    [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}
    [MeasurableSpace (OriginalWholeTag944 m A B T)]
    [MeasurableSingletonClass (OriginalWholeTag944 m A B T)]
    {D : CompleteRawStep (n := n) (m := m) (A := A) (B := B) (T := T) (K := K) S O y}

def hold (W : Type) (x : S) : W × Y → (S × W) × Y := Prod.map (Prod.mk x) id

theorem hold_measurable (W : Type) [MeasurableSpace W] (x : S) :
    Measurable (hold (Y := Y) W x) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

theorem Policy.hold (P : Policy D) (ν : Measure Y) [SFinite ν] (x : S) :
    (rawStep D (Measure.dirac x)).prod ν =
      ((conditional D x).prod ν).map (hold _ x) := by
  haveI := P.conditional_probability x
  have h : Measurable (Prod.mk x : WholeSample m A B T K → _) :=
    measurable_const.prodMk measurable_id
  have hj := Measure.map_prod_map (conditional D x) ν h (measurable_id (α := Y))
  rw [Measure.map_id] at hj
  rw [P.at_prefix]
  exact hj

#print axioms XuGap.Forward.Suffix.formula
#print axioms XuGap.Forward.hold
#print axioms XuGap.Forward.hold_measurable
#print axioms XuGap.Forward.Policy.hold

end XuGap.Forward
