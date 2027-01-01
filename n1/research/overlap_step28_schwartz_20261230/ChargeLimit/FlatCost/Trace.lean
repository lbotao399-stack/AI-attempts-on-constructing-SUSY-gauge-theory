import ChargeLimit.FlatCost.Insert

/-! The quadratic trace bound for a product goes through the free factors on the two linear terms and the Hilbert–Schmidt pairing on the mixed term. -/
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

lemma Budget.right (h : Budget cut r E a) (k : Free cut X) :
    Budget cut r (E*X) (a*‖X‖) := by
  refine ⟨mul_nonneg h.pos (norm_nonneg _),?_,?_,?_⟩
  · rw [← mul_assoc (r:ℝ)]
    exact (Schatten.right _ _).trans (mul_le_mul_of_nonneg_right h.size (norm_nonneg _))
  · rw [← mul_assoc (r:ℝ)]
    exact (Schatten.insert E k.covariance).trans
      (mul_le_mul_of_nonneg_right h.relative (norm_nonneg _))
  intro B Y hb hy
  rw [Matrix.mul_assoc,← Matrix.mul_assoc X,← Matrix.mul_assoc X]
  refine (h.test _ Y (k.mul hb) hy).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_mul_le X B)
    (norm_nonneg Y)) (mul_nonneg (sq_nonneg _) h.pos)).trans_eq (by ring)

lemma Budget.pair (h : Budget cut r E a) (k : Budget cut r F b)
    (hx : Free cut X) (Y : FieldOp N) :
    ‖Matrix.trace (E * F * (X * green cut * Y))‖ ≤ (r:ℝ)^2*(a*b)*(‖X‖ * ‖Y‖) := by
  refine (Propagator.trace_pair E F hx Y).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul h.size k.relative (Schatten.nonneg _) (mul_nonneg r.property h.pos)).trans_eq
    (by ring)

theorem trace_change (hb : Free cut B) (hd : Free cut D)
    (h : Budget cut r (A-B) a) (k : Budget cut r (C-D) b)
    (hx : Free cut X) (hy : Clean Y) :
    ‖Matrix.trace ((A*C-B*D) * (X * green cut * Y))‖ ≤
      (r:ℝ)^2*(‖B‖*b+a*‖D‖+a*b)*(‖X‖*‖Y‖) := by
  rw [show A*C-B*D = B*(C-D)+(A-B)*D+(A-B)*(C-D) by noncomm_ring,
    Matrix.add_mul,Matrix.trace_add,mul_add ((r:ℝ)^2),add_mul _ _ (‖X‖*‖Y‖)]
  exact (norm_add_le _ _).trans (add_le_add
    (((k.left hb).add (h.right hd)).test X Y hx hy) (h.pair k hx Y))

end ChargeLimit.FlatCost
