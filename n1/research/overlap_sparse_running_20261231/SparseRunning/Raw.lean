import SparseRunning.Witness
import LatticeDag.Energy.Flux
import LatticeDag.Split.Fields.Refl1

/-! Ordered two-point determinant before division. The subtraction may be chosen afresh on each original lattice. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open LatticeDag.Charges GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Decay
namespace SparseRunning

abbrev Shift := ℕ → ℕ → Label → Test → ℂ

variable {tr : Trajectory} (R : Renormalization tr)

def detPair (z : Shift) (V Vb : Label) (f g : Test) (i N : ℕ) :=
  wordInt R z i N [(V,f),(Vb,g)] * vac tr i N -
    wordInt R z i N [(V,f)] * wordInt R z i N [(Vb,g)]

theorem ordered (z : Shift) (V Vb : Label) (f g : Test) (i N : ℕ) :
    detPair R z V Vb f g i N = R.corr i N ![V,Vb] ![f,g] * vac tr i N ^ 2 := by
  rw [Energy.corr_two R z]
  change _ = (wordInt R z i N [(V,f),(Vb,g)] / vac tr i N -
    wordInt R z i N [(V,f)] / vac tr i N * (wordInt R z i N [(Vb,g)] / vac tr i N)) * _
  have hv := Split.vac_ne tr i N
  unfold detPair
  field_simp
  ring

theorem any_shift (z w : Shift) (V Vb : Label) (f g : Test) (i N : ℕ) :
    detPair R z V Vb f g i N = detPair R w V Vb f g i N := by
  rw [ordered,ordered]

def scale (tr : Trajectory) (h : ℝ) (m i N : ℕ) :=
  radius h m ^ 2 * ‖vac tr i N‖ ^ 2

theorem scale_pos (tr : Trajectory) (h : ℝ) (m i N : ℕ) : 0 < scale tr h m i N := by
  unfold scale
  have := radius_pos h m
  have := norm_pos_iff.mpr (Split.vac_ne tr i N)
  positivity

theorem priced (z : Shift) (V Vb : Label) (f g : Test) (h : ℝ) (m i N : ℕ) :
    ‖detPair R z V Vb (dilate (radius h m) f) (dilate (radius h m) g) i N‖ =
      ‖observe (fun _ => R.corr i N) V Vb f g h m‖ * scale tr h m i N := by
  have r := radius_pos h m
  simp only [ordered,observe, scale, norm_mul, norm_inv, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos r]
  field_simp
  ring

end SparseRunning

#print axioms SparseRunning.ordered
#print axioms SparseRunning.any_shift
#print axioms SparseRunning.scale_pos
#print axioms SparseRunning.priced
