import EdgeStep

/-! # Summing consecutive cutoffs before removing the smearing -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)

variable {K L : ℝ} {k l : ℕ}

def edgePrice (K L : ℝ) (m : ℕ) := K*L*(3^m * ((m+2).factorial:ℝ))

theorem edgePrice_nonneg (hK : 0 ≤ K) (hL : 0 ≤ L) (m : ℕ) : 0 ≤ edgePrice K L m := by
  unfold edgePrice; positivity

include hc hd in
theorem edgeStage_unit (hX : cutGrowth s X K k) (hY : cutGrowth s Y L l)
    (hz : 0 ≤ z.re) {i : ℕ} (hi : d ≤ i) (ht : 1 ≤ (i:ℝ)) :
    z.re^(k+l+2) *
     ‖edgeStage J d (cutAt s (i+1:ℕ) X) (cutAt s (i+1:ℕ) Y) z -
       edgeStage J d (cutAt s i X) (cutAt s i Y) z‖ ≤
      2 * edgePrice K L (k+l) / i - 2 * edgePrice K L (k+l) / (i+1:ℕ) := by
  have ha := hX.1
  have hb := hY.1
  have hu : 0 < (i:ℝ)+1 := by positivity
  push_cast
  refine (mul_le_mul_of_nonneg_left (edgeStage_step hc hd X Y hz hi (by linarith :
    (i:ℝ) ≤ i+1)) (by positivity : 0 ≤ z.re^(k+l+2))).trans ?_
  have h := mul_le_mul (hX.2 _ hu) (hY.2 _ hu) (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    (by positivity : 0 ≤ z.re^(k+l+2))).trans ?_
  calc
    _ = K*L * (z.re^(k+l+2) * ((1+((i:ℝ)+1))^(k+l) * Real.exp (-z.re*i))) := by
      rw [pow_add (1+((i:ℝ)+1)) k l]; ring
    _ ≤ K*L * ((3^(k+l)*(((k+l+2).factorial):ℝ)) / (i:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (edge_power _ hz ht) (by positivity)
    _ = edgePrice K L (k+l)/(i:ℝ)^2 := by rw [edgePrice, ← mul_div_assoc]
    _ ≤ _ := by
      have hp := edgePrice_nonneg ha hb (k+l)
      have hi' : 0 < (i:ℝ) := by linarith
      rw [div_sub_div _ _ hi'.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hp hi'.le)]

include hc hd in
theorem edgeStage_prefix (hX : cutGrowth s X K k) (hY : cutGrowth s Y L l)
    (hz : 0 ≤ z.re) {i j : ℕ} (hi : d ≤ i) (ht : 1 ≤ (i:ℝ)) (hij : i ≤ j) :
    z.re^(k+l+2) *
     ‖edgeStage J d (cutAt s j X) (cutAt s j Y) z -
       edgeStage J d (cutAt s i X) (cutAt s i Y) z‖ ≤
      2 * edgePrice K L (k+l) / i - 2 * edgePrice K L (k+l) / j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h : (i:ℝ) ≤ j := Nat.cast_le.mpr hj
    have t := edgeStage_unit hc hd hX hY hz (hi.trans h) (ht.trans h)
    refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
      (edgeStage J d (cutAt s j X) (cutAt s j Y) z) _) (by positivity :
        0 ≤ z.re^(k+l+2))).trans ?_
    rw [mul_add]
    exact (add_le_add t ih).trans_eq (by ring)

theorem edgeStage_error (hX : cutGrowth s X K k) (hY : cutGrowth s Y L l)
    (hz : 0 ≤ z.re) {i : ℕ} (hi : d ≤ i) (ht : 1 ≤ (i:ℝ)) :
    z.re^(k+l+2) *
     ‖edgeOrder hc hd X Y z - edgeStage J d (cutAt s i X) (cutAt s i Y) z‖ ≤
      2 * edgePrice K L (k+l) / i := by
  have hp := edgePrice_nonneg hX.1 hY.1 (k+l)
  let A := edgeStage J d (cutAt s i X) (cutAt s i Y) z
  let t := z.re^(k+l+2)
  have ht' : 0 ≤ t := by unfold t; positivity
  change t * ‖edgeOrder hc hd X Y z - A‖ ≤ 2 * edgePrice K L (k+l) / i
  rw [← Real.norm_of_nonneg ht', ← norm_smul]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [ContinuousLinearMap.smul_apply, norm_smul,Real.norm_of_nonneg ht',
    ContinuousLinearMap.sub_apply]
  apply le_of_tendsto (((edgeStage_limit hc hd X Y hz u).sub_const (A u)).norm.const_mul t)
  filter_upwards [eventually_ge_atTop i] with j hj
  have b := edgeStage_prefix hc hd hX hY hz hi ht hj
  refine (mul_le_mul_of_nonneg_left
    ((edgeStage J d (cutAt s j X) (cutAt s j Y) z - A).le_opNorm u) ht').trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b.trans (sub_le_self _ (by positivity))) (norm_nonneg _)

#print axioms XuGap.EnergyUnits.edgePrice_nonneg
#print axioms XuGap.EnergyUnits.edgeStage_unit
#print axioms XuGap.EnergyUnits.edgeStage_prefix
#print axioms XuGap.EnergyUnits.edgeStage_error

end EnergyUnits
end XuGap
