import ChargeLimit.FlatGauge.Transverse

/-! Axial links are exactly one except at the chosen cuts and the physical seam. The two exceptional sets may overlap. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

lemma forward {n : ℕ} [NeZero n] {z : ZMod n} (hz : z ≠ -1) :
    (z+1).val = z.val+1 := by
  have h : (↑(z.val+1) : ZMod n) = z+1 := by rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  have ht : z.val+1 < n := by
    by_contra! he
    have hu := ZMod.val_lt z
    rw [show z.val+1 = n by omega,ZMod.natCast_self] at h
    exact hz (eq_neg_iff_add_eq_zero.mpr h.symm)
  rw [← h,ZMod.val_natCast_of_lt ht]

lemma axial (V : GaugeField N) (i : Fin 4) (x : Paper.Lattice N) (z : ZMod L.val)
    (hx : x i ≠ -1) (hz : (↑(x i).val : ZMod L.val)+z ≠ -1) :
    sweep (L:=L) V i z (x,i) = 1 := by
  have he : depth (L:=L) i z (x+unitStep i) = depth (L:=L) i z x + 1 := by
    simp only [depth,Pi.add_apply,unitStep,Pi.single_eq_same,forward hx,Nat.cast_add,
      Nat.cast_one,add_right_comm _ (1:ZMod L.val) z,forward hz]
  rw [sweep,gaugeTransform,rotation,rotation,he,back_next,mul_inv_cancel]

def fee {n : ℕ} (z : ZMod n) : ℝ := if z = -1 then 4 else 0

lemma fee_nn {n : ℕ} (z : ZMod n) : 0 ≤ fee z := by
  unfold fee
  split <;> norm_num

lemma seam (V : GaugeField N) (i : Fin 4) (x : Paper.Lattice N) (z : ZMod L.val) :
    chord (sweep (L:=L) V i z (x,i))^2 ≤ fee (x i) + fee ((↑(x i).val : ZMod L.val)+z) := by
  have hb := pow_le_pow_left₀ (Force.chord_nonneg _)
    (Force.chord_bound (sweep (L:=L) V i z (x,i))) 2
  norm_num at hb
  by_cases hx : x i = -1
  · refine hb.trans (le_add_of_le_of_nonneg (by rw [fee,if_pos hx]) (fee_nn _))
  by_cases hz : (↑(x i).val : ZMod L.val)+z = -1
  · refine hb.trans (le_add_of_nonneg_of_le (fee_nn _) (by rw [fee,if_pos hz]))
  rw [axial (L:=L) V i x z hx hz,Forest.su.unit,zero_pow (by decide : 2 ≠ 0)]
  exact add_nonneg (fee_nn _) (fee_nn _)

end ChargeLimit.FlatGauge
