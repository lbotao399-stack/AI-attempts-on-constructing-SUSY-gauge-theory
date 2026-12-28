import XuGap.KernelLocal

/-!
# Passing local operator approximation to a supervariation of a Wilson integral
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} {m : ℕ} {r : ℝ} {Q D : ℝ → H →L[ℂ] H}
    {p : Bool} {u : WeylPair}
    (A : WilsonWord (H →L[ℂ] H)) (P : FinitePart)

theorem WilsonWord.local_variation
    (hq : ∀ c : ℝ, 0 < c → ‖Q c‖ ≤ 2*Real.sqrt c)
    (h : ∀ t, 0 ≤ t → Nonempty (FieldApprox X physicalUnit r true
      (variationSlice Q (S.restore m (A.field t))))) :
    SliceApprox X physicalUnit r true (variationSlice Q (S.restore m (A.integrated P))) := by
  let Y (c : ℝ) := (bandAct (Q c) false).comp (S.restoreAt m c)
  let K := (‖A.integrated P‖+1)*2^(m+m)
  refine A.slice_approx P (m := m+m+1) (r := 4*K) Y ?_ h
  intro a ha
  apply SliceGrowth.variation (D := S.restore m a) _ hq
  exact (S.restore_growth m a).enlarge le_rfl
    (mul_le_mul_of_nonneg_right ha (by positivity))

theorem WilsonWord.local_restore
    (h : ∀ t, 0 ≤ t → Nonempty (FieldApprox X physicalUnit r p
      (S.restore m (A.field t)))) :
    SliceApprox X physicalUnit r p (S.restore m (A.integrated P)) := by
  let K := (‖A.integrated P‖+1)*2^(m+m)
  refine A.slice_approx P (m := m+m) (r := K) (S.restoreAt m) ?_ h
  intro a ha
  exact (S.restore_growth m a).enlarge le_rfl
    (mul_le_mul_of_nonneg_right ha (by positivity))

#print axioms XuGap.WilsonWord.local_variation
#print axioms XuGap.WilsonWord.local_restore

end XuGap
