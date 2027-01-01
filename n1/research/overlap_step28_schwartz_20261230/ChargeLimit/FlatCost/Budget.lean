import ChargeLimit.RelativeGluino

/-! The length parameter r has no upper cutoff. The two Hilbert–Schmidt estimates cost one power and the color-tested trace costs two. -/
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

structure Budget (cut : Paper.Lattice N) (r : ℝ≥0) (E : FieldOp N) (a : ℝ) : Prop where
  pos : 0 ≤ a
  size : hs E ≤ r*a
  relative : hs (E * green cut) ≤ r*a
  test : ∀ X Y, Free cut X → Clean Y →
    ‖Matrix.trace (E * (X * green cut * Y))‖ ≤ (r:ℝ)^2*a * (‖X‖ * ‖Y‖)

lemma Budget.trace (h : Budget cut r E a) : ‖Matrix.trace (E * green cut)‖ ≤ (r:ℝ)^2*a := by
  simpa using h.test _ _ (Free.one cut) Clean.one

lemma Budget.zero (cut : Paper.Lattice N) (r : ℝ≥0) : Budget cut r 0 0 := by
  constructor
  · exact le_rfl
  · rw [Schatten.zero,mul_zero]
  · rw [Matrix.zero_mul,Schatten.zero,mul_zero]
  intro X Y _ _
  simp

lemma Budget.mono (h : Budget cut r E a) (he : a ≤ b) : Budget cut r E b := by
  have ht := mul_le_mul_of_nonneg_left he r.property
  refine ⟨h.pos.trans he,h.size.trans ht,h.relative.trans ht,fun X Y hx hy => ?_⟩
  exact (h.test X Y hx hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (by positivity))

lemma Budget.add (h : Budget cut r E a) (k : Budget cut r F b) : Budget cut r (E+F) (a+b) := by
  refine ⟨add_nonneg h.pos k.pos,?_,?_,?_⟩
  · rw [mul_add]
    exact (Schatten.add _ _).trans (add_le_add h.size k.size)
  · rw [Matrix.add_mul,mul_add]
    exact (Schatten.add _ _).trans (add_le_add h.relative k.relative)
  intro X Y hx hy
  rw [Matrix.add_mul,Matrix.trace_add,mul_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.test X Y hx hy) (k.test X Y hx hy))

end ChargeLimit.FlatCost
