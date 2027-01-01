import ChargeLimit.FlatCost.Trace

/-! Two decompositions of the product difference. The linear estimate uses the actual left operator and the free right operator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatCost

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
open scoped NNReal
variable {N : ℕ+} {cut : Paper.Lattice N} {A B C D E F X Y : FieldOp N}
  {a b c d : ℝ} {r : ℝ≥0}

lemma absorb (r : ℝ≥0) (ha : 0 ≤ a) (hb : 0 ≤ b) (c d : ℝ) :
    c*((r:ℝ)*b)+((r:ℝ)*a)*d ≤ r*(c*b+a*d+a*b) := by
  rw [mul_add (r:ℝ) (_ + _)]
  exact (le_of_eq (by ring)).trans (le_add_of_nonneg_right
    (mul_nonneg r.property (mul_nonneg ha hb)))

theorem Budget.change (hb : Free cut B) (hd : Free cut D)
    (h : Budget cut r (A-B) a) (k : Budget cut r (C-D) b)
    (hx : ‖A‖ ≤ c) (hy : ‖B‖ ≤ c) (hz : ‖D‖ ≤ d) :
    Budget cut r (A*C-B*D) (c*b+a*d+a*b) := by
  have hu := absorb r h.pos k.pos c d
  have hc := (norm_nonneg _).trans hx
  have hh := (norm_nonneg _).trans hz
  have he : A*C-B*D = A*(C-D)+(A-B)*D := by noncomm_ring
  refine ⟨add_nonneg (add_nonneg (mul_nonneg hc k.pos) (mul_nonneg h.pos hh))
    (mul_nonneg h.pos k.pos),?_,?_,?_⟩
  · rw [he]
    refine (Schatten.add _ _).trans ((add_le_add (Schatten.left _ _)
      (Schatten.right _ _)).trans ((add_le_add ?_ ?_).trans hu))
    · exact mul_le_mul hx k.size (Schatten.nonneg _) hc
    exact mul_le_mul h.size hz (norm_nonneg _) (mul_nonneg r.property h.pos)
  · rw [he,Matrix.add_mul,Matrix.mul_assoc A]
    refine (Schatten.add _ _).trans ((add_le_add (Schatten.left _ _)
      (Schatten.insert _ hd.covariance)).trans ((add_le_add ?_ ?_).trans hu))
    · exact mul_le_mul hx k.relative (Schatten.nonneg _) hc
    exact mul_le_mul h.relative hz (norm_nonneg _) (mul_nonneg r.property h.pos)
  intro X Y hX hY
  have ht := add_le_add (mul_le_mul_of_nonneg_right hy k.pos)
    (mul_le_mul_of_nonneg_left hz h.pos)
  exact (trace_change hb hd h k hX hY).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) (sq_nonneg _)) (by positivity))

end ChargeLimit.FlatCost
