import SignedChangeSpin

/-!
# A uniform exponential bound after the full four-volume count
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

theorem volume_decay {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    x^4 * Real.exp (-(2*r*x)) ≤ (24/r^4) * Real.exp (-(r*x)) := by
  have h0 := Real.pow_div_factorial_le_exp (r*x) (mul_nonneg hr.le hx) 4
  norm_num [Nat.factorial] at h0
  have h1 : x^4 * Real.exp (-(r*x)) ≤ 24/r^4 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [mul_comm (x^4),←mul_pow]
    linarith
  rw [show -(2*r*x)=-(r*x)+-(r*x) by ring,Real.exp_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

theorem scale_growth (hL : 1 < L) (j : ℕ) : (j:ℝ)+1 ≤ (L:ℝ)^j := by
  have hn : j+1 ≤ L^j :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hL j)
  exact_mod_cast hn

theorem scale_decay {r : ℝ} (hr : 0 < r) (hL : 1 < L) (m j : ℕ) :
    ((m*L^j:ℕ):ℝ)^4 * Real.exp (-(2*r*((m*L^j:ℕ):ℝ))) ≤
      (24/r^4) * Real.exp (-(r*m)) * Real.exp (-(r*m))^j := by
  refine (volume_decay hr (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc (24/r^4),←Real.exp_nat_mul,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  rw [Nat.cast_mul,Nat.cast_pow]
  linarith [mul_le_mul_of_nonneg_left (scale_growth hL j) (show 0 ≤ r*m by positivity)]

def scalePrice (L : ℕ) (b B G : ℝ) :=
  3*((L:ℝ)^4+1)*logChange L b B G*(24/(rate L b*L/2)^4)

theorem scalePrice_nonneg (L : ℕ) (b B : ℝ) {G : ℝ} (hg : 0 ≤ G) :
    0 ≤ scalePrice L b B G := by
  have h := logChange_nonneg L b B hg
  unfold scalePrice
  positivity

theorem pressureChange_decay [NeZero L] {G : ℝ} (hb : 0 < b) (hL : 1 < L) (hg : 0 ≤ G)
    (B : ℝ) (m j : ℕ) :
    pressureChange L (m*L^j) b B G ≤
      scalePrice L b B G * Real.exp (-(rate L b*L/2*m)) * Real.exp (-(rate L b*L/2*m))^j := by
  have h1 := logChange_nonneg L b B hg
  have h2 := rate_pos (L:=L) hb
  have h3 := scale_decay (by positivity : 0 < rate L b*L/2) hL m j
  unfold pressureChange scalePrice
  rw [Nat.cast_mul (m*L^j) L]
  have he : rate L b * (((m*L^j:ℕ):ℝ)*L) = 2*(rate L b*L/2)*((m*L^j:ℕ):ℝ) := by ring
  rw [he]
  convert mul_le_mul_of_nonneg_left h3 (show 0 ≤ 3*((L:ℝ)^4+1)*logChange L b B G by positivity) using 1 <;> ring

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.volume_decay
#print axioms XuGap.MagneticGrid.SignedCell.scale_growth
#print axioms XuGap.MagneticGrid.SignedCell.scale_decay
#print axioms XuGap.MagneticGrid.SignedCell.scalePrice
#print axioms XuGap.MagneticGrid.SignedCell.scalePrice_nonneg
#print axioms XuGap.MagneticGrid.SignedCell.pressureChange_decay

/-!
# Summability on all geometric scales with a uniform large-period bound
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

open Filter Topology
variable [NeZero L] {B G : ℝ}

theorem pressure_series (hb : 0 < b) (hL : 1 < L) (hg : 0 ≤ G) (B : ℝ) (hm : 0 < m) :
    Summable (fun j : ℕ => pressureChange L (m*L^j) b B G) ∧
    (∑' j : ℕ, pressureChange L (m*L^j) b B G) ≤
      scalePrice L b B G * Real.exp (-(rate L b*L/2*m)) / (1-Real.exp (-(rate L b*L/2))) := by
  let r := rate L b*L/2
  let q := Real.exp (-(r*m))
  have h0 := rate_pos (L:=L) hb
  have hr : 0 < r := by unfold r; positivity
  have hq : q ≤ Real.exp (-r) := Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right
    hr.le (by exact_mod_cast hm)))
  have h1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  have h2 := (hasSum_geometric_of_lt_one (Real.exp_pos (-(r*m))).le (hq.trans_lt h1)).mul_left
    (scalePrice L b B G*q)
  have h3 : Summable (fun j : ℕ => pressureChange L (m*L^j) b B G) :=
    Summable.of_nonneg_of_le (fun _ => pressureChange_nonneg _ _ _ _ hg)
      (pressureChange_decay hb hL hg B m) h2.summable
  refine ⟨h3,(h3.tsum_le_tsum (pressureChange_decay hb hL hg B m) h2.summable).trans ?_⟩
  rw [h2.tsum_eq,←div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (mul_nonneg (scalePrice_nonneg _ _ _ hg) (Real.exp_pos _).le)
    (sub_pos.mpr h1) (sub_le_sub_left hq _)

theorem pressure_limit (hb : 0 < b) (hL : 1 < L) (hg : 0 ≤ G) (B : ℝ) :
    Tendsto (fun m : ℕ => ∑' j : ℕ, pressureChange L (m*L^j) b B G) atTop (𝓝 0) := by
  let r := rate L b*L/2
  have h0 := rate_pos (L:=L) hb
  have hr : 0 < r := by unfold r; positivity
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-r)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have hx := (hq.const_mul (scalePrice L b B G)).div_const (1-Real.exp (-r))
  rw [mul_zero,zero_div] at hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
  · exact Eventually.of_forall (fun m => tsum_nonneg (fun j => pressureChange_nonneg _ _ _ _ hg))
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [←Real.exp_nat_mul,show (m:ℝ)* -r = -(r*m) by ring]
    exact (pressure_series hb hL hg B hm).2

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.pressure_series
#print axioms XuGap.MagneticGrid.SignedCell.pressure_limit

/-!
# Finite products with a common nonnegative weight, allowing exact zeros
-/
noncomputable section
namespace XuGap.MagneticGrid.SignedCell
open scoped BigOperators Matrix Matrix.L2OpNorm ComplexOrder
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryCurvedGramError948
open XuGap.ActualStationaryCurvedGramInverse948 (pure pure_geometry)
open XuGap.ActualNativeTorusLift (Torus)
open XuGap.ActualNativePhysicalSignDefect
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 170000
variable {m L : ℕ} {I J K : Type} {a b δ : ℝ}

variable {d x y : ℝ}

theorem positive_ratio (hx : 0 < x) (hy : 0 < y) (h : |Real.log x-Real.log y| ≤ d) :
    x ≤ Real.exp d*y ∧ y ≤ Real.exp d*x := by
  constructor
  · have hs := (abs_le.mp h).2
    have ht := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hs)
    rwa [Real.exp_add,Real.exp_log hx,Real.exp_log hy] at ht
  · have hs : Real.log y-Real.log x ≤ d := by linarith [(abs_le.mp h).1]
    have ht := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hs)
    rwa [Real.exp_add,Real.exp_log hx,Real.exp_log hy] at ht

theorem common_product {X Y D : ℕ → ℝ} (s : Finset ℕ) {g : ℝ}
    (hg : 0 ≤ g) (h : ∀ j ∈ s, 0 < X j ∧ 0 < Y j ∧ |Real.log (X j)-Real.log (Y j)| ≤ D j)
    (hd : (∑ j ∈ s, D j) ≤ d) :
    let x := g*∏ j ∈ s, X j
    let y := g*∏ j ∈ s, Y j
    x ≤ Real.exp d*y ∧ y ≤ Real.exp d*x := by
  have hx := Finset.prod_pos (fun i hi => (h i hi).1)
  have hy := Finset.prod_pos (fun i hi => (h i hi).2.1)
  have he : |Real.log (∏ j ∈ s, X j) - Real.log (∏ j ∈ s, Y j)| ≤ d := by
    rw [Real.log_prod s X (fun i hi => (h i hi).1.ne'),Real.log_prod s Y (fun i hi => (h i hi).2.1.ne'),
      ←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i hi => (h i hi).2.2).trans hd)
  obtain ⟨h1,h2⟩ := positive_ratio hx hy he
  exact ⟨(mul_le_mul_of_nonneg_left h1 hg).trans_eq (mul_left_comm _ _ _),
    (mul_le_mul_of_nonneg_left h2 hg).trans_eq (mul_left_comm _ _ _)⟩

theorem scale_product [NeZero L] {G : ℝ} (hb : 0 < b) (hL : 1 < L) (hg : 0 ≤ G)
    (B : ℝ) (hm : 0 < m) {X Y : ℕ → ℝ} (s : Finset ℕ) {g : ℝ} (hw : 0 ≤ g)
    (h : ∀ j ∈ s, 0 < X j ∧ 0 < Y j ∧
      |Real.log (X j)-Real.log (Y j)| ≤ pressureChange L (m*L^j) b B G) :
    let x := g*∏ j ∈ s, X j
    let y := g*∏ j ∈ s, Y j
    let d := ∑' j : ℕ, pressureChange L (m*L^j) b B G
    x ≤ Real.exp d*y ∧ y ≤ Real.exp d*x :=
  common_product s hw h ((pressure_series hb hL hg B hm).1.sum_le_tsum s
    (fun _ _ => pressureChange_nonneg _ _ _ _ hg))

end XuGap.MagneticGrid.SignedCell
end

#print axioms XuGap.MagneticGrid.SignedCell.positive_ratio
#print axioms XuGap.MagneticGrid.SignedCell.common_product
#print axioms XuGap.MagneticGrid.SignedCell.scale_product
