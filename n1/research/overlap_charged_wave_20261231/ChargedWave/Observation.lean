import ChargedWave.Lattice
import ChargedWave.Cut

/-! The two bounds compare unnormalized integrals with the square of their own vacuum. The lower test uses an upper price for the plus channel only. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning
namespace ChargedWave

variable {tr : Trajectory} {R : Renormalization tr} {n : Names} {f g : Test}
  {h : ℝ} {m i N : ℕ} {u t b c B : ℝ}

structure Row (R : Renormalization tr) (n : Names) (f g : Test) (h : ℝ) (m i N : ℕ)
    (u t b c B : ℝ) : Prop where
  p : 0 < u
  q : 0 < t
  valid : Bounds (observed R n f g h m i N u t) b c B

theorem low (z : Shift) (row : Row R n f g h m i N u t b c B)
    {ε D : ℝ} (hd : 0 < D) (price : 3 * B * (D⁻¹ ^ 2 + D⁻¹ ^ 2) < 8 * ε)
    (p : D ≤ u) (q : D ≤ t) :
    rawSize R z n f g h m i N < ε * scale tr h m i N := by
  have r := (inv_cut (row.valid.bp.le.trans row.valid.size) hd p q).trans_lt price
  have t' := (upper_lattice R n f g h m i N z row.p row.q row.valid).trans_lt
    (mul_lt_mul_of_pos_right r (scale_pos tr h m i N))
  rw [mul_assoc (8:ℝ)] at t'
  linarith only [t']

theorem high (z : Shift) (row : Row R n f g h m i N u t b c B)
    {d K : ℝ} (q : 0 < d) (p : u ≤ K) (price : 4*d * K^2 < c) :
    d * scale tr h m i N < rawSize R z n f g h m i N := by
  have r := lower_cut row.p p price q
  have t' := (mul_lt_mul_of_pos_right r (scale_pos tr h m i N)).trans_le
    (lower_lattice R n f g h m i N z row.p row.q row.valid)
  rw [mul_assoc (4:ℝ)] at t'
  linarith only [t']

end ChargedWave

#print axioms ChargedWave.low
#print axioms ChargedWave.high
