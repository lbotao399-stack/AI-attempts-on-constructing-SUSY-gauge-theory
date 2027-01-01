import ChargeLimit.APTransform
import ChargeLimit.APBlocks

/-! A column test for a general momentum transfer. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (wave)

lemma band_action (τ : Lattice N → Lattice N) (b : Lattice N → Block) (x : Lattice N)
    (u v : Slot) :
    (fourier cut * band τ b) (x,u) (q,v) = wave cut (frequency (τ q)) x * b q u v := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Propagator.fourier,band,Matrix.of_apply,ite_mul,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_ite,mul_zero,Finset.sum_ite_eq']

lemma by_column {A : FieldOp N} {τ : Lattice N → Lattice N} {b : Lattice N → Block}
    (h : ∀ (x : Lattice N) (u v : Slot) (q : Lattice N),
      (A * fourier cut) (x,u) (q,v) = wave cut (frequency (τ q)) x * b q u v) :
    hat cut A = band τ b := by
  apply (hat_iff cut _ _).mpr
  ext ⟨x,u⟩ ⟨q,v⟩
  rw [h,band_action]

end ChargeLimit.Screening
