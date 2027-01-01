import ChargeLimit.FlatCost.Sparse
import ChargeLimit.FlatGauge.Control
import Paper.Index

/-! The real adjoint difference has quadratic diagonal entries at every link. There is no small-link restriction here. -/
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
open ComplexLink (Small place shift mark mark_norm Color spin)
open Relative (core)
open Force (chord)
variable {V : GaugeField N} {i : Fin 4} {W : Paper.Lattice N → Color}
  {u : Paper.Lattice N → ℝ}

lemma real_column (g : SU2) (a : Fin 3) : ∑ b, adjoint g b a ^ 2 = 1 := by
  have hh := congrArg (fun M : Color => M a a) (adjoint_unitary g).1
  change (star (adjoint g) * adjoint g) a a = (1 : Color) a a at hh
  simpa only [Matrix.mul_apply,Matrix.star_apply,adjoint_real,← sq,Matrix.one_apply_eq] using hh

lemma away (g : SU2) (a b : Fin 3) : ‖(adjoint g - 1) a b‖ ≤ 2 * chord g :=
  (YM.CF.norm_entry _ _ _).trans (adjoint_near g)

lemma diagonal (g : SU2) (a : Fin 3) : ‖(adjoint g - 1) a a‖ ≤ 2 * (2 * chord g)^2 := by
  have h := norm_sum_le Finset.univ (fun b => (adjoint g - 1) b a ^ 2)
  rw [← ComplexLink.column_identity _ _ (real_column g a),norm_mul,norm_neg,Complex.norm_two] at h
  have ht : (∑ b, ‖(adjoint g - 1) b a ^ 2‖) ≤ ∑ _b : Fin 3, (2 * chord g)^2 :=
    Finset.sum_le_sum fun b _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (away g b a) _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at ht
  linarith only [h,ht,sq_nonneg (2 * chord g)]

def field (cut : Paper.Lattice N) (V : GaugeField N) (i : Fin 4) (x : Paper.Lattice N) :=
  mark cut i x • (adjoint (V (x,i)) - 1)

lemma small_field (cut : Paper.Lattice N) (V : GaugeField N) (i : Fin 4) :
    Small (field cut V i) (fun x => 2 * chord (V (x,i))) := by
  constructor
  · intro x a b
    rw [field,Matrix.smul_apply,norm_smul,mark_norm,one_mul]
    exact away _ _ _
  intro x a
  rw [field,Matrix.smul_apply,norm_smul,mark_norm,one_mul]
  exact diagonal _ _

end ChargeLimit.FlatCost
