import ChargeLimit.IdealColor

/-! A spin action on each Fourier column suffices for both color diagonality and commutation. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

variable {B C X Y : FieldOp N}

lemma scaled_complete (A : FieldOp N) (cut : Lattice N) :
    A * fourier cut * star (fourier cut) = (N.val:ℂ)^4 • A := by
  rw [Matrix.mul_assoc,complete,mul_smul_comm,Matrix.mul_one]

lemma on_columns (cut : Lattice N) (h : ∀ q, A *ᵥ (fourier cut).col q = B *ᵥ (fourier cut).col q) :
    A = B := by
  have he : A * fourier cut = B * fourier cut := by
    ext p q
    rw [times_column,times_column,h]
  have hn : (N.val:ℂ)^4 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr N.pos.ne')
  apply smul_right_injective _ hn
  change (N.val:ℂ)^4 • A = (N.val:ℂ)^4 • B
  rw [← scaled_complete A cut,← scaled_complete B cut,he]

lemma clean_basis (cut : Lattice N) (h : ∀ q, ∃ B : FieldOp N,
    Clean B ∧ A *ᵥ (fourier cut).col q = B *ᵥ (fourier cut).col q) : Clean A := by
  have hc := Clean.fourier cut
  have he : Clean (A * fourier cut) := by
    intro p q hd
    obtain ⟨B,hB,hq⟩ := h q
    rw [times_column,hq,← times_column]
    exact hB.mul hc p q hd
  have ht := he.mul hc.star
  rw [scaled_complete] at ht
  intro p q hd
  have hh := ht p q hd
  rw [Matrix.smul_apply,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr N.pos.ne'))

theorem spin_basis (cut : Lattice N) (h : ∀ q, ∃ S : Dispersion.Spin,
    A *ᵥ (fourier cut).col q = onSpin S *ᵥ (fourier cut).col q) : Free cut A := by
  constructor
  · apply clean_basis cut
    intro q
    obtain ⟨S,hS⟩ := h q
    exact ⟨_,Clean.spin S,hS⟩
  apply on_columns cut
  intro q
  obtain ⟨S,hS⟩ := h q
  have hj := column cut q
  have hv : Joint cut (frequency q.1) (A *ᵥ (fourier cut).col q) := by
    rw [hS]
    intro i
    rw [Matrix.mulVec_mulVec,← spin_hop,← Matrix.mulVec_mulVec,hj i,Matrix.mulVec_smul]
  rw [← Matrix.mulVec_mulVec,green_action hv,← Matrix.mulVec_mulVec,green_action hj,
    Matrix.mulVec_smul]

end ChargeLimit.Propagator
