import ChargeLimit.Plaquettes.Energy

/-! The protected local two-gluino amplitude has the same thermal scale as the curvature. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}
variable {z : SU2} {R : ℝ}

def Thermal.low (H : Thermal c R) := fraction * H.lo

theorem Thermal.low_pos (H : Thermal c R) : 0 < H.low := mul_pos fraction_pos H.positive

theorem Thermal.contact (H : Thermal c R) (hc : IsCutoff c) (hn : 2 ≤ N.val)
    (hb : H.threshold ≤ β) (hl : Real.log β ≤ R * count N)
    (x : Paper.Lattice N) (h : i ≠ j) :
    H.low ≤ β * Contact.measured β c x i j ∧ β * Contact.measured β c x i j ≤ H.hi := by
  obtain ⟨hu,hv⟩ := H.pointwise hn hb hl 1 false (fineSite x) h
  rw [variance_fine] at hu hv
  obtain ⟨he,hf⟩ := measured_sandwich hc β x h
  have hp := zero_le_one.trans (H.large.trans hb)
  refine ⟨?_,(mul_le_mul_of_nonneg_left hf hp).trans hv⟩
  refine (mul_le_mul_of_nonneg_left hu fraction_pos.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he hp

theorem Thermal.signed (H : Thermal c R) (hc : IsCutoff c) (hw : Finite.IndexWindow N c)
    (hn : 2 ≤ N.val) (hb : H.threshold ≤ β) (hl : Real.log β ≤ R * count N)
    (x : Paper.Lattice N) (h : i ≠ j) :
    H.low ≤ β * ‖expectation β c (Contact.localPair x i j)‖ ∧
    β * ‖expectation β c (Contact.localPair x i j)‖ ≤ H.hi := by
  rw [Contact.coincident_eq hc hw,Complex.norm_real,Real.norm_of_nonneg
    (Contact.measured_pos hc β x h).le]
  exact H.contact hc hn hb hl x h

end ChargeLimit.Plaquettes
