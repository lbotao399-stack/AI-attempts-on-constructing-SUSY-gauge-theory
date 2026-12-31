import ChargeLimit.Slice
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Half-open cells in the exact coordinates and Lebesgue measure of
the target. The joint identity includes the empty tuple. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

def box (a : ℝ) (p : Paper.Space) : Set Paper.Space :=
  WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Ico (p i) (p i + a))

lemma box_measurable (a : ℝ) (p : Paper.Space) : MeasurableSet (box a p) :=
  (PiLp.volume_preserving_ofLp (Fin 4)).measurable
    (MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico)

lemma box_volume (a : ℝ) (p : Paper.Space) : volume (box a p) = (ENNReal.ofReal a)^4 := by
  have hm : MeasurableSet (Set.univ.pi (fun i => Ico (p i) (p i+a))) :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico
  rw [box,(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage hm.nullMeasurableSet,
    Real.volume_pi_Ico]
  simp

def cell (a : ℝ) (p : Points k) : Set (Points k) :=
  Set.univ.pi fun j => box a (p j)

lemma cell_measurable (a : ℝ) (p : Points k) : MeasurableSet (cell a p) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => box_measurable _ _

theorem volume_cell (a : ℝ) (p : Points k) :
    volume (cell a p) = (ENNReal.ofReal a)^(4*k) := by
  rw [cell,volume_pi_pi]
  simp only [box_volume,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]

lemma block_integrable (a : ℝ) (p : Points k) (z : ℂ) :
    Integrable ((cell a p).indicator (fun _ => z)) :=
  (integrableOn_const (C:=z) (show volume (cell a p) ≠ ⊤ by
    rw [volume_cell]; finiteness)).integrable_indicator (cell_measurable a p)

theorem block_integral (ha : 0 < a) (p : Points k) (z : ℂ) :
    (∫ x, (cell a p).indicator (fun _ => z) x) = (a:ℂ)^(4*k) * z := by
  rw [integral_indicator_const z (cell_measurable a p),measureReal_def,volume_cell,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal ha.le,Complex.real_smul,Complex.ofReal_pow]

end ChargeLimit.Cubes
