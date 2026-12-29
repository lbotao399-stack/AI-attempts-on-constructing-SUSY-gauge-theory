import XuGap.ActualStationaryWeightedGramProduct948

/-! The original Curvature (6) smallness is in pure exponential
row/column weights. Only afterwards spend half the analytic radius
to gain the polynomial mark radius in the stationary roster; never
tighten the original curvature threshold by a hidden L^3. -/
noncomputable section
namespace XuGap.ActualStationaryWeightedGramReserve948
open scoped BigOperators Matrix
open Matrix
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.NativeStationaryInheritanceWeight947

theorem rooted_from_pure (a b d:ℝ) (hba:b<a) (hd:0≤d):
    rootedWeight b d≤(1+(a-b)⁻¹)*Real.exp (a*d) := by
  have hp:0<a-b:=sub_pos.mpr hba
  have hd':0≤(a-b)*d:=mul_nonneg hp.le hd
  have h1:1≤Real.exp ((a-b)*d):=Real.one_le_exp_iff.mpr hd'
  have h2:(a-b)*d≤Real.exp ((a-b)*d):=by linarith [Real.add_one_le_exp ((a-b)*d)]
  have h3:d≤(a-b)⁻¹*Real.exp ((a-b)*d):=by
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ hp).mpr (by linarith [mul_comm d (a-b)])
  have hs:1+d≤(1+(a-b)⁻¹)*Real.exp ((a-b)*d):=by rw [add_mul,one_mul]; linarith
  unfold rootedWeight
  calc
    _≤((1+(a-b)⁻¹)*Real.exp ((a-b)*d))*Real.exp (b*d):=
      mul_le_mul_of_nonneg_right hs (Real.exp_nonneg _)
    _=_:=by rw [mul_assoc,←Real.exp_add]; congr 2; ring

variable {I:Type*} [Fintype I]
theorem actual_rooted_budget (d:I→I→ℝ) (hd:∀ i j,0≤d i j) (a b C:ℝ) (hba:b<a)
    (A:Matrix I I ℂ) (hA:bound (fun i j=>Real.exp (a*d i j)) A C):
    bound (fun i j=>rootedWeight b (d i j)) A ((1+(a-b)⁻¹)*C) := by
  have hc:0≤(1+(a-b)⁻¹):=add_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr hba.le))
  have h(i j:I):cost (fun i j=>rootedWeight b (d i j)) A i j≤
      (1+(a-b)⁻¹)*cost (fun i j=>Real.exp (a*d i j)) A i j:=by
    unfold cost
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (rooted_from_pure a b (d i j) hba (hd _ _)) (norm_nonneg _)
  constructor
  · intro i
    calc
      _≤∑ j,(1+(a-b)⁻¹)*cost (fun i j=>Real.exp (a*d i j)) A i j:=Finset.sum_le_sum fun j _=>h i j
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hA.1 i) hc
  · intro j
    calc
      _≤∑ i,(1+(a-b)⁻¹)*cost (fun i j=>Real.exp (a*d i j)) A i j:=Finset.sum_le_sum fun i _=>h i j
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hA.2 j) hc

end XuGap.ActualStationaryWeightedGramReserve948
end
#print axioms XuGap.ActualStationaryWeightedGramReserve948.rooted_from_pure
#print axioms XuGap.ActualStationaryWeightedGramReserve948.actual_rooted_budget
