import HeldChart.Offset

/-! Control each scalar offset and each entire Haar factor on the same neighborhood for all held and unheld positions. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

open WickJets
variable {J ι E : Type} [Fintype J] [Fintype ι] [DecidableEq J]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : J × Fin 3 ≃ ι) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) {g : ℝ} {S : Set (ι → ℝ)}
    {K : ℕ} {t D B C R : ℝ}

variable (h : Control K C) (ht : 0 ≤ t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (hb : 0 ≤ B) (x : E)
    (p : ∀ j, speed K x t D (fun w => fundamental (U w j)))
    (q : ∀ j ∈ s, speed K x t B (fun w => a w j))

omit [Fintype J] [DecidableEq J] in
include h ht lt hd hb p q in
theorem component (z : S) (i : ι) (hi : i ∈ mask coord s) :
    speed K x t (rate K C D + B) (displacement coord u U a g z i) := by
  let j := (coord.symm i).1
  have f := offset_rate h ht lt hd (p j) (fixed coord u U a g z j)
  have l := f.sub (q j ((mask_iff coord s i).mp hi)) ht (nonnegative h hd) hb
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (coord.symm i).2
  have b : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    rw [one_mul]
    exact norm_le_pi_norm y (coord.symm i).2
  have e : displacement coord u U a g z i = L ∘ (fun w =>
      logarithm (fundamental (fixed coord u U a g z j * (U w j)⁻¹)) - a w j) := by
    funext w
    rw [displacement]
    simp only [at_link]
    rfl
  rw [e]
  exact l.linear _ b

omit [Fintype J] [DecidableEq J] in
include h ht lt hd p in
theorem density_bound (z : S) (i : s) :
    density 0 / 2 ≤ haar coord s u U a g z i x ∧
      priced K x (rate K C D) C (haar coord s u U a g z i) := by
  refine ⟨(lower _).le,?_⟩
  have e : haar coord s u U a g z i = (fun w =>
      density (logarithm (fundamental (fixed coord u U a g z i.val * (U w i.val)⁻¹)))) := by
    funext w
    rw [haar,at_link]
  rw [e]
  exact haar_rate h ht lt hd (p i.val) _

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.component
#print axioms XuGap.HeldChart.density_bound
