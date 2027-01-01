import ChargeLimit.IdealLight

/-! One perturbation bound controlling the Hilbert-Schmidt norm, relative Hilbert-Schmidt norm and trace against free factors. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Relative

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
variable {N : ℕ+} {cut : Lattice N} {A B C D E F X Y : FieldOp N} {a b c : ℝ}

structure Bound (cut : Lattice N) (E : FieldOp N) (a : ℝ) : Prop where
  size : hs E ≤ a
  relative : hs (E * green cut) ≤ a
  test : ∀ X Y, Free cut X → Clean Y →
    ‖Matrix.trace (E * (X * green cut * Y))‖ ≤ a * (‖X‖ * ‖Y‖)

lemma Bound.nonneg (h : Bound cut E a) : 0 ≤ a := (Schatten.nonneg E).trans h.size

lemma Bound.op (h : Bound cut E a) : ‖E‖ ≤ a := (Schatten.operator E).trans h.size

lemma Bound.trace (h : Bound cut E a) : ‖Matrix.trace (E * green cut)‖ ≤ a := by
  simpa using h.test _ _ (Free.one cut) Clean.one

lemma Bound.zero (cut : Lattice N) : Bound cut 0 0 := by
  constructor
  · exact Schatten.zero.le
  · rw [Matrix.zero_mul,Schatten.zero]
  intro X Y _ _
  simp

lemma Bound.mono (h : Bound cut E a) (he : a ≤ b) : Bound cut E b := by
  refine ⟨h.size.trans he,h.relative.trans he,fun X Y hx hy => ?_⟩
  exact (h.test X Y hx hy).trans (mul_le_mul_of_nonneg_right he (by positivity))

lemma Bound.add (h : Bound cut E a) (k : Bound cut F b) : Bound cut (E+F) (a+b) := by
  constructor
  · exact (Schatten.add _ _).trans (add_le_add h.size k.size)
  · rw [Matrix.add_mul]
    exact (Schatten.add _ _).trans (add_le_add h.relative k.relative)
  intro X Y hx hy
  rw [Matrix.add_mul,Matrix.trace_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.test X Y hx hy) (k.test X Y hx hy))

lemma Bound.scale (h : Bound cut E a) (z : ℂ) : Bound cut (z • E) (‖z‖ * a) := by
  constructor
  · rw [Schatten.scale]
    exact mul_le_mul_of_nonneg_left h.size (norm_nonneg _)
  · rw [smul_mul_assoc,Schatten.scale]
    exact mul_le_mul_of_nonneg_left h.relative (norm_nonneg _)
  intro X Y hx hy
  rw [smul_mul_assoc,Matrix.trace_smul,norm_smul,mul_assoc ‖z‖]
  exact mul_le_mul_of_nonneg_left (h.test X Y hx hy) (norm_nonneg z)

end ChargeLimit.Relative
