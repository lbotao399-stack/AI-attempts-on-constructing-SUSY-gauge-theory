import SchwartzGramContinuity
import CutoffConvergence

/-!
# Compact exhaustion of actual Gram entries

This bridge separates convergence of the actual support-preserving cutoff in
the Schwartz topology from the now established joint continuity of the actual
reflected canonical Gram. No pointwise convergence is used as a substitute.
-/
open Filter
open scoped Topology SchwartzMap
namespace Step18.Canonical
noncomputable section

/-- Both arguments use the same canonical hierarchy and concrete cutoff family.
The two Schwartz convergence proofs may be supplied by the cutoff theorem. -/
theorem halfGram_compactCutoff_tendsto
    (S : Hierarchy) (R : LabelReflection) (axis : Fin 4) (u : ℝ)
    (w v : HalfWord axis u)
    (hw : Tendsto (fun n => compactCutoff n w.val.test) atTop (𝓝 w.val.test))
    (hv : Tendsto (fun n => compactCutoff n v.val.test) atTop (𝓝 v.val.test)) :
    Tendsto (fun n => compactSourceGram S R axis u (w.compactCutoff n) (v.compactCutoff n)) atTop
      (𝓝 (halfGram S actualJointTensor R axis u w v)) := by
  have ht := sourceGram_tendsto S R axis u w.val.labels v.val.labels hw hv
  have he (n : ℕ) : compactSourceGram S R axis u (w.compactCutoff n) (v.compactCutoff n) =
      sourceGram S actualJointTensor R axis u
        ⟨w.val.length, w.val.labels, compactCutoff n w.val.test⟩
        ⟨v.val.length, v.val.labels, compactCutoff n v.val.test⟩ :=
    compactSourceGram_eq S actualJointTensor R axis u (w.compactCutoff n) (v.compactCutoff n)
  simp_rw [he]
  exact ht

/-- Actual compact exhaustion converges to each original full-Schwartz Gram
entry; the cutoff estimates and joint continuity are both proved. -/
theorem actual_compactGram_tendsto
    (S : Hierarchy) (R : LabelReflection) (axis : Fin 4) (u : ℝ)
    (w v : HalfWord axis u) :
    Tendsto (fun n => compactSourceGram S R axis u (w.compactCutoff n) (v.compactCutoff n)) atTop
      (𝓝 (halfGram S actualJointTensor R axis u w v)) :=
  halfGram_compactCutoff_tendsto S R axis u w v (compactCutoff_tendsto w.val.test) (compactCutoff_tendsto v.val.test)

#print axioms actual_compactGram_tendsto
#print axioms halfGram_compactCutoff_tendsto
end
end Step18.Canonical
