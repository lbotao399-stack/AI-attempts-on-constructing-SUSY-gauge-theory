import ChargeLimit.APColumn
import ChargeLimit.APTensor

/-! Free spin action and the signed forward translation in the same Fourier frame. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker

lemma col_entry (cut : Lattice N) (u v : Slot) (x q : Lattice N) :
    (fourier cut).col (q,v) (x,u) =
      if u = v then Dispersion.wave cut (frequency q) x else 0 := rfl

lemma from_spin {A : FieldOp N} {b : Lattice N → Spin}
    (h : ∀ (q : Lattice N) (v : Slot), A *ᵥ (fourier cut).col (q,v) =
      onSpin (b q) *ᵥ (fourier cut).col (q,v)) :
    Diagonal cut A (fun q => spin (b q)) := by
  apply Diagonal.of_hat
  apply by_column
  rintro x ⟨s,a⟩ ⟨t,c⟩ q
  change (A *ᵥ (fourier cut).col (q,t,c)) (x,s,a) = _
  rw [h,Dispersion.on_spin]
  simp only [col_entry,Prod.mk.injEq,spin,prod,kroneckerMap_apply,
    Matrix.one_apply,id_eq]
  by_cases he : a = c
  · simp [he,mul_ite,mul_comm]
  simp [he]

lemma on_spin (cut : Lattice N) (S : Spin) :
    Diagonal cut (onSpin S) (fun _ => spin S) :=
  from_spin (b:=fun _ => S) fun _ _ => rfl

lemma hop (cut : Lattice N) (i : Fin 4) :
    Diagonal cut (T cut i) (fun q => frequency q i • (1:Block)) := by
  apply Diagonal.of_hat
  apply by_column
  intro x u v q
  change (hopping cut (trivialField N) i *ᵥ (fourier cut).col (q,v)) (x,u) = _
  rw [Propagator.column cut (q,v) i]
  simp only [Pi.smul_apply,smul_eq_mul,col_entry,Matrix.smul_apply,
    Matrix.one_apply,id_eq]
  split_ifs <;> simp [mul_comm]

end ChargeLimit.Screening
