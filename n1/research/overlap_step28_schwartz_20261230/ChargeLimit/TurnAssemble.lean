import ChargeLimit.TurnWilson
import ChargeLimit.TurnPrice

/-! Relative Wilson variation uniform in the period, cut and normalized input. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

open Relative (Bound)
open Propagator (green)
variable {N : ℕ+} {cut : Lattice N} {k : Fin 4} {A : Tree.Links N}
variable {u : Lattice N → ℝ} {L : Lattice N → Color} {s : ℝ}

open Chart.Coordinates (vector vector_bound total_nonneg total_norm)
variable {x : Lattice N} {P : Patch}

open Relative (core width)

lemma negate {E : FieldOp N} (h : Bound cut E s) : Bound cut (-E) s := by
  simpa using h.real (-1)

lemma average {E F : FieldOp N} (h : Bound cut E s) (k : Bound cut F s) :
    Bound cut ((1/2:ℝ) • (E+F)) s :=
  ((h.add k).real (1/2:ℝ)).mono (by rw [abs_of_pos (by norm_num)]; linarith)

lemma unit_spin {E : FieldOp N} (h : Bound cut E s) (S : Dispersion.Spin)
    (hs : onSpin S ∈ unitary (FieldOp N)) : Bound cut (onSpin S * E) s := by
  have he := h.left (Propagator.spin_free cut S)
  rwa [CStarRing.norm_of_mem_unitary hs,one_mul] at he

lemma both {E F : FieldOp N} (h : Bound cut E s) (k : Bound cut F s) (i : Fin 4) :
    Bound cut (spin i E F) (2*s) := by
  rw [spin,sub_eq_add_neg,two_mul]
  exact (negate (average h k)).add
    (unit_spin (average h (negate k)) _ (Tail.gamma_unit N i))

lemma axes {f : Fin 4 → FieldOp N} (h : ∀ i, Bound cut (f i) s) :
    Bound cut (∑ i, f i) (4*s) := by
  rw [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (le_of_eq (by ring))

theorem assemble (cut : Lattice N) (h : length A * ‖z‖ < P.radius)
    (hl : P.K * (length A * ‖z‖) ≤ 1) :
    Bound cut (wilson cut A z - core cut) (4800 * (P.K * (length A * ‖z‖))) := by
  rw [wilson,add_sub_cancel_left]
  refine unit_spin ?_ _ (Tail.chir_unit N)
  rw [show (4800:ℝ) * (P.K * (length A * ‖z‖)) =
     4 * (2 * (600 * (P.K * (length A * ‖z‖)))) by ring]
  refine axes fun i => ?_
  obtain ⟨hf,hb⟩ := orientations cut i h hl
  exact both hf hb i

end ChargeLimit.ComplexLink
