import SelectedSector.CountableWords
import SelectedSector.MatrixLift

/-! The bounded source alphabet uses only the basis heat matrices
at the single prescribed decreasing sequence of times and rational
displacements. It generates precisely the full compact vacuum space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S) (Ω : S.resolution.smooth)

variable {J : Type} (b : J → ι)

def letters : (J × ℕ) ⊕ OriginalU06RationalMomentum851 → H →L[ℂ] H
  | .inl (j,n) => (M (b j)).matrix (originalWordHeatTime851 n)
  | .inr x => S.move (originalU06RationalMomentum851 x)

variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

theorem Match.matrix_combo {Y : OriginalU06HeatFamily851 S} {Z : Finset J} {c : J → ℂ}
    (h : Match D (boundary Y) (Reading.combine Z c (boundary ∘ (M ∘ b))))
    {t : ℝ} (ht : 0 < t) :
    Y.matrix t = ∑ j ∈ Z, c j • (M (b j)).matrix t := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [←originalU06Origin_heat851 Y ht,h.combo]
  simp only [Function.comp_apply,originalU06Origin_heat851,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,inner_sum,inner_smul_right]

def BasisTests (D : Variations S V) (M : ι → OriginalU06HeatFamily851 S) (b : J → ι) : Prop :=
  ∀ i, ∃ Z : Finset J, ∃ c : J → ℂ,
    Match D (boundary (M i)) (Reading.combine Z c (boundary ∘ (M ∘ b)))

theorem alphabet_spans (h : BasisTests D M b) :
    compactSpan M Ω ≤ (boundedSpan (letters M b) Ω).topologicalClosure := by
  let K := (boundedSpan (letters M b) Ω).topologicalClosure
  have hc : IsClosed (K:Set H) := (boundedSpan (letters M b) Ω).isClosed_topologicalClosure
  apply compactSpan_le M Ω hc
  · intro x v hv
    exact originalU06RationalMomentum_dense851.induction_on x
      (hc.preimage (S.move_strong v)) (fun y => bounded_mem (letters M b) Ω (.inr y) hv)
  · intro i n v hv
    obtain ⟨Z,c,he⟩ := h i
    rw [he.matrix_combo M b (originalWordHeatTime_pos851 n),ContinuousLinearMap.sum_apply]
    exact K.sum_mem (fun j _ => K.smul_mem _ (bounded_mem (letters M b) Ω (.inl (j,n)) hv))
  · exact (boundedSpan (letters M b) Ω).le_topologicalClosure (Submodule.subset_span ⟨[],rfl⟩)

variable (adj : ∀ i, ∃ B : OriginalU06HeatFamily851 S, ∀ t : ℝ, 0 < t →
  ∀ x y : H, ⟪x,B.matrix t y⟫_ℂ = conj ⟪y,(M i).matrix t x⟫_ℂ)

include adj in
theorem alphabet_exact (h : BasisTests D M b) (hΩ : S.cut 0 Ω = Ω) :
    (boundedSpan (letters M b) Ω).topologicalClosure = (compactSpan M Ω).topologicalClosure := by
  apply le_antisymm _ ((compactSpan M Ω).topologicalClosure_minimal (alphabet_spans M Ω b h)
    (Submodule.isClosed_topologicalClosure _))
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  induction l with
  | nil => exact (compactSpan M Ω).le_topologicalClosure (Submodule.subset_span ⟨[],rfl⟩)
  | cons a l ih =>
    rcases a with ⟨j,n⟩|x
    · exact compact_matrix M Ω adj hΩ (b j) (originalWordHeatTime_pos851 n) ih
    · exact compact_read M Ω hΩ ih (translationWave_bounded
        (splitPosition (originalU06RationalMomentum851 x)))

include adj in
theorem compact_roster [Countable J] (h : BasisTests D M b)
    (hΩ : S.cut 0 Ω = Ω) (hr : HeatReach M Ω) :
    ∃ r : ℕ → List (Insert ι), Dense (↑(Submodule.span ℂ
      (range (fun n => (chain (Insert.act M) Ω (r n):H)))) : Set H) := by
  have hd := (heatReach_iff M Ω adj hΩ).mp hr
  have ht : Dense (boundedSpan (letters M b) Ω : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top,alphabet_exact M Ω b adj h hΩ]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mp hd
  letI := separable_bounded _ _ ht
  exact countable_dense_span (fun l => (chain (Insert.act M) Ω l:H)) hd

#print axioms XuGap.SelectedSector.letters
#print axioms XuGap.SelectedSector.Match.matrix_combo
#print axioms XuGap.SelectedSector.BasisTests
#print axioms XuGap.SelectedSector.alphabet_spans
#print axioms XuGap.SelectedSector.alphabet_exact
#print axioms XuGap.SelectedSector.compact_roster
end XuGap.SelectedSector
