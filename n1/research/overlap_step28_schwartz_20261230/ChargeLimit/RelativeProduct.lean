import ChargeLimit.RelativeBound

/-! Left and right free insertions and the product of two perturbations. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Relative

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
variable {N : ℕ+} {cut : Lattice N} {A B C D E F X Y : FieldOp N} {a b c : ℝ}

lemma Bound.left (h : Bound cut E a) (k : Free cut X) : Bound cut (X*E) (‖X‖*a) := by
  have ha := h.nonneg
  constructor
  · exact (Schatten.left _ _).trans (mul_le_mul_of_nonneg_left h.size (norm_nonneg _))
  · rw [Matrix.mul_assoc]
    exact (Schatten.left _ _).trans (mul_le_mul_of_nonneg_left h.relative (norm_nonneg _))
  intro B Y hb hy
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc E,Matrix.mul_assoc (B * green cut)]
  refine (h.test B _ hb (hy.mul k.color)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_mul_le Y X)
    (norm_nonneg B)) ha).trans_eq (by ring)

lemma Bound.right (h : Bound cut E a) (k : Free cut X) : Bound cut (E*X) (a*‖X‖) := by
  have ha := h.nonneg
  constructor
  · exact (Schatten.right _ _).trans (mul_le_mul_of_nonneg_right h.size (norm_nonneg _))
  · exact (Schatten.insert E k.covariance).trans
      (mul_le_mul_of_nonneg_right h.relative (norm_nonneg _))
  intro B Y hb hy
  rw [Matrix.mul_assoc,← Matrix.mul_assoc X,← Matrix.mul_assoc X]
  refine (h.test _ Y (k.mul hb) hy).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_mul_le X B)
    (norm_nonneg Y)) ha).trans_eq (by ring)

lemma Bound.mul (h : Bound cut E a) (k : Bound cut F b) : Bound cut (E*F) (a*b) := by
  constructor
  · exact (Schatten.left _ _).trans (mul_le_mul h.op k.size (Schatten.nonneg _) h.nonneg)
  · rw [Matrix.mul_assoc]
    exact (Schatten.left _ _).trans (mul_le_mul h.op k.relative (Schatten.nonneg _) h.nonneg)
  intro X Y hx _
  refine (Propagator.trace_pair E F hx Y).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul h.size k.relative (Schatten.nonneg _) h.nonneg)
    (by positivity)

theorem Bound.change (ha : Free cut B) (hc : Free cut D)
    (h : Bound cut (A-B) a) (k : Bound cut (C-D) b) :
    Bound cut (A*C-B*D) ((‖B‖+a)*b+a*‖D‖) := by
  rw [show A*C-B*D = B*(C-D)+(A-B)*(C-D)+(A-B)*D by noncomm_ring,add_mul]
  exact ((k.left ha).add (h.mul k)).add (h.right hc)

end ChargeLimit.Relative
