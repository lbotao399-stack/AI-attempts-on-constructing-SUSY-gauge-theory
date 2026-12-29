import ResidualLaw.SeaBlocks

/-! Absolute high-window and unrestricted bounds on every finite set
of original squared heights. A mark can change with the height. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap
open OriginalMeasure OriginalMeasure.Occupied
open ActualFiniteSU2OverlapU01 ActualU2VacuumSign ActualU2PfaffianBinomial ActualU2GWAlgebra
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
variable (h : gaugeDensity β U ≠ 0) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
open scoped ComplexConjugate
open Finset

include h hm hm1 in
theorem sea_block_length {s : ℝ} (hs : 0 ≤ s) (b : Bool) (x : Test (Slot n)) :
    Real.sqrt (s + m^2*(1-s)) * rowLength (x ᵥ* sea_block U m s b) ≤
      rowLength (x ᵥ* atom U s) := by
  obtain ⟨hp,hq⟩ := sea_height_lower hm hm1 hs
  have hd := hp.trans_le hq
  have a : rowPower (x ᵥ* sea_block U m s b) =
      ((if b then 1 else (1-m)^2 * (1-s)) / (s + m^2*(1-s))) * rowPower (x ᵥ* atom U s) := by
    apply Complex.ofReal_injective
    rw [row_gram,sea_block_power β U h hm hm1 hs,row_scale_right,rowMetric_smul,
      Complex.ofReal_mul,rowPower_inner,row_atom_pair h]
  apply le_of_sq_le_sq _ (rowLength_nn _)
  rw [mul_pow,Real.sq_sqrt hd.le,rowLength_sq,rowLength_sq,a,← mul_assoc,mul_div_cancel₀ _ hd.ne']
  apply mul_le_of_le_one_left (rowPower_nn _)
  split
  · exact le_rfl
  · exact (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ hs)).trans
      (by simpa using pow_le_pow_left₀ (sub_nonneg.mpr hm1) (sub_le_self (1:ℝ) hm.le) 2)

include h hm hm1 in
theorem sea_sharp_point {s : ℝ} (hs : 0 ≤ s) (b : Bool) (x y : Test (Slot n)) :
    Real.sqrt (s + m^2*(1-s)) * ‖sea_entry U m s b x y‖ ≤
      rowLength (x ᵥ* atom U s) * rowLength (y ᵥ* atom U s) := by
  have e : atom U s * sea_block U m s b = sea_block U m s b := by
    rw [sea_block,← mul_assoc,(atom_fibre h s).sq]
  rw [sea_entry,← project_second e (sea_block_skew β U h hm hm1 s b) x y]
  refine (mul_le_mul_of_nonneg_left (row_pair_bound _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sea_block_length β U h hm hm1 hs b x) (rowLength_nn _)

variable {S : Finset ℝ} (hp : ∀ s ∈ S, 0 ≤ s)
include h hm hm1 hp in
theorem sea_sharp (mark : ℝ → Bool) (x y : Test (Slot n)) :
    ∑ s ∈ S, Real.sqrt (s + m^2*(1-s)) * ‖sea_entry U m s (mark s) x y‖ ≤
      rowLength x * rowLength y :=
  (sum_le_sum fun s hs => sea_sharp_point β U h hm hm1 (hp s hs) (mark s) x y).trans
    (spectral_products h S x y)

include h hm hm1 hp in
theorem sea_high (mark : ℝ → Bool) (x y : Test (Slot n)) (w : ℝ → ℂ)
    {H : ℝ} (hH : 0 ≤ H) (hw : ∀ s ∈ S, ‖w s‖ ≤ H * Real.sqrt (s + m^2*(1-s))) :
    ∑ s ∈ S, ‖w s * sea_entry U m s (mark s) x y‖ ≤ H * (rowLength x * rowLength y) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sea_sharp β U h hm hm1 hp mark x y) hH)
  rw [Finset.mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw s hs) (norm_nonneg _)

include h hm hm1 hp in
theorem sea_unweighted (mark : ℝ → Bool) (x y : Test (Slot n)) :
    ∑ s ∈ S, ‖sea_entry U m s (mark s) x y‖ ≤ rowLength x * rowLength y / m := by
  rw [le_div_iff₀ hm,mul_comm,Finset.mul_sum]
  refine le_trans (sum_le_sum ?_) (sea_sharp β U h hm hm1 hp mark x y)
  intro s hs
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (Real.le_sqrt_of_sq_le (sea_height_lower hm hm1 (hp s hs)).2)

#print axioms XuGap.sea_block_length
#print axioms XuGap.sea_sharp_point
#print axioms XuGap.sea_sharp
#print axioms XuGap.sea_high
#print axioms XuGap.sea_unweighted
end XuGap
