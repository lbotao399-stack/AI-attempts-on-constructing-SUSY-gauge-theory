import ChargeLimit.Periodic.Blocks

/-! The four diagonal momentum copies of a ghost have uniform norm and difference bounds. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FlatGauge (block)
open FiniteDet (copies slot)
variable {N : ℕ+} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : Mat (Lattice N × I) (Lattice N × J)} {K : ℝ}
variable {n : ℝ} {T : ℂ → Mat (Lattice N × Sc) (Lattice N × Sc)}

lemma copies_norm (Y : Mat (Lattice N × Sc) (Lattice N × Sc)) :
    ‖copies Y‖ ≤ 16 * ‖Y‖ := by
  have h (a b : Pol) : ‖block (copies Y) a b‖ ≤ ‖Y‖ := by
    by_cases h : a = b
    · have he : block (copies Y) a b = block Y () () := by ext; simp [block,copies,h]
      rw [he]
      exact compressed _ _ _
    rw [show block (copies Y) a b = 0 by ext; simp [block,copies,h],norm_zero]
    exact norm_nonneg _
  exact (blocks_bound h).trans_eq (by simp [Pol]; ring)

lemma copies_sub (Y Z : Mat (Lattice N × Sc) (Lattice N × Sc)) :
    copies (Y-Z) = copies Y - copies Z := by
  ext a b
  simp only [copies,of_apply,Matrix.sub_apply]
  split <;> simp

lemma Bound.lift (ht : Bound n K T) :
    Bound n (16*K) (fun t => copies (T t)) := by
  refine ⟨by linarith [ht.one],fun z hz => ?_⟩
  obtain ⟨ha,hb⟩ := ht.estimate z (by nlinarith)
  rw [← copies_sub]
  exact ⟨(copies_norm _).trans (by linarith only [ha]),
    (copies_norm _).trans (by linarith only [hb])⟩

end ChargeLimit.VectorLoop.WindowBound
