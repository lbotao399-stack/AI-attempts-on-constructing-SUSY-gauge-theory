import ChargeLimit.FlatCost.Color
import ChargeLimit.FlatCost.Wilson

/-! Match the sparse estimates to both antiperiodic hopping contributions and then to the Hermitian Wilson matrix. -/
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

def step (cut : Paper.Lattice N) (V : GaugeField N) (i : Fin 4) :=
  place (shift N i) (field cut V i)

lemma step_eq (cut : Paper.Lattice N) (V : GaugeField N) (i : Fin 4) :
    step cut V i = hopping cut V i - hopping cut (trivialField N) i := by
  ext p q
  simp only [step,place,field,Matrix.of_apply,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.one_apply,hopping,mark,smul_eq_mul,trivialField,adjoint_one]
  change (if p.1 + unitStep i = q.1 ∧ _ then _ else _) = _
  by_cases hx : p.1 + unitStep i = q.1
  · by_cases hs : p.2.1 = q.2.1
    · simp only [hx,hs,true_and,if_true,one_mul,mul_sub]
    simp [hs]
  simp [hx]

lemma reverse (cut : Paper.Lattice N) (V : GaugeField N) (i : Fin 4) :
    (step cut V i)ᵀ = star (hopping cut V i) - star (hopping cut (trivialField N) i) := by
  have hr (X : GaugeField N) : (hopping cut X i)ᵀ = star (hopping cut X i) := by
    ext p q
    simp only [Matrix.transpose_apply,Matrix.star_apply,hopping,Matrix.of_apply,
      Matrix.one_apply,apply_ite star,star_mul,star_one,star_zero,star_neg,adjoint_real]
    split_ifs <;> ring
  rw [step_eq,Matrix.transpose_sub,hr,hr]

theorem kernel_eq (cut : Paper.Lattice N) (V : GaugeField N) :
    hermitianWilson cut V - core cut =
      onSpin gammaFive * ∑ i, spin i (step cut V i) (step cut V i)ᵀ := by
  rw [sub_eq_iff_eq_add',core,hermitianWilson,hermitianWilson,Paper.wilson,Paper.wilson,
    ← Matrix.mul_add,add_assoc,← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [reverse,step_eq,ComplexLink.spin_change]

end ChargeLimit.FlatCost
