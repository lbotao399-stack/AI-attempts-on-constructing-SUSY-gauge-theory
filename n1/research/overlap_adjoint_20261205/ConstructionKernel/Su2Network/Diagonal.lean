import Su2Network.Radius

/-! Keep the slot at which each trace is closed. The sum at this slot is bounded independently of volume. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {d : Window} {A : Chart n → Op n} {b : ℝ}

def term (A : Op n) (i : Slot n) (k : ℕ) :=
  (1/(k+1:ℂ)) * (A^(k+1)) i i

def diagonal (A : Op n) (i : Slot n) := ∑' k, term A i k

theorem denominator (k : ℕ) : ‖(1/(k+1:ℂ))‖ ≤ 1 := by
  rw [one_div,norm_inv,← Nat.cast_succ,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_pos k))

theorem term_expand (h : FineRows d A b) (hb : 0 ≤ b) (hs : b ≤ 1/2)
    (i : Slot n) (k : ℕ) :
    Expands d i.1 i.1 (fun u => term (A u) i k) (b * (1/2)^k) := by
  apply (((h.pow (k+1)).entry i i).scale (1/(k+1:ℂ))).mono
  apply (mul_le_of_le_one_left (pow_nonneg hb _) (denominator k)).trans
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hs k) hb

theorem term_sum (h : FineRows d A b) (hb : 0 ≤ b) (hs : b ≤ 1/2)
    {u : Chart n} (hu : Inside d.radius u) (i : Slot n) :
    Summable (fun k => term (A u) i k) :=
  Summable.of_norm_bounded _ (small_sum b).summable
    (fun k => (term_expand h hb hs i k).bound hu)

theorem diagonal_rows (h : FineRows d A b) (hb : 0 ≤ b) (hs : b ≤ 1/2)
    (i : Slot n) :
    Expands d i.1 i.1 (fun u => -(1/2:ℂ) * diagonal (A u) i) b := by
  have he := Expands.sum (F:=fun k u => term (A u) i k)
    (G:=fun u => diagonal (A u) i) (term_expand h hb hs i) (small_sum b).summable
    (fun _ hu => (term_sum h hb hs hu i).hasSum)
  apply (he.scale (-(1/2):ℂ)).mono
  rw [(small_sum b).tsum_eq,norm_neg,show ‖(1/2:ℂ)‖=1/2 by norm_num]
  linarith

theorem diagonal_total (h : FineRows d A b) (hb : 0 ≤ b) (hs : b ≤ 1/2)
    {u : Chart n} (hu : Inside d.radius u) :
    ∑ i, (-(1/2:ℂ) * diagonal (A u) i) = -(1/2:ℂ) * Scalar.series (A u) 1 := by
  rw [← Finset.mul_sum]
  unfold diagonal Scalar.series
  rw [← Summable.tsum_finsetSum (f:=fun i k => term (A u) i k) (fun i _ => term_sum h hb hs hu i)]
  simp only [term,logTerm,one_pow,Matrix.trace,Matrix.diag_apply,Finset.mul_sum]

end XuGap.Su2Construction.Network
end
