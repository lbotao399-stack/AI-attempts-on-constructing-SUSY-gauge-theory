import Recovered.Amounts

/-! Normalize each positive shell separately with an arbitrary strictly positive reference term. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}


variable {r : ℝ}

def shellForm (L : Micro S) (k : ℕ) : C(PairBox,ℝ) →ₗ[ℝ] ℝ where
  toFun h := amount L (shell k*h)
  map_add' a b := by rw [mul_add,map_add]
  map_smul' r a := by rw [mul_smul_comm,map_smul]; rfl

theorem shell_bound (L : Micro S) (k : ℕ) (h : C(PairBox,ℝ)) :
    |shellForm L k h| ≤ ‖h‖ * amount L (shell k) := by
  have u (x : PairBox) := h.norm_coe_le_norm x
  simp only [Real.norm_eq_abs,abs_le] at u
  rw [abs_le,←smul_eq_mul,←map_smul,←map_neg]
  exact ⟨amount_order L (fun x => by
    change -(‖h‖ * shell k x) ≤ shell k x * h x
    rw [mul_comm ‖h‖,←mul_neg]
    exact mul_le_mul_of_nonneg_left (u x).1 (shell_pos _ _)),
    amount_order L (fun x => by
      change shell k x * h x ≤ ‖h‖ * shell k x
      rw [mul_comm ‖h‖]
      exact mul_le_mul_of_nonneg_left (u x).2 (shell_pos _ _))⟩

def divisor (L : Micro S) (k : ℕ) (r : ℝ) := r + amount L (shell k)

theorem divisor_pos (L : Micro S) (k : ℕ) (a : 0 < r) : 0 < divisor L k r :=
  add_pos_of_pos_of_nonneg a (amount_pos L (shell_pos _))

def innerLaw (L : Micro S) (k : ℕ) (a : 0 < r) : PairBall := by
  let f := (divisor L k r)⁻¹ • shellForm L k
  have v := divisor_pos L k a
  have b (h : C(PairBox,ℝ)) : ‖f h‖ ≤ 1*‖h‖ := by
    change ‖(divisor L k r)⁻¹ * shellForm L k h‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr v),one_mul,inv_mul_le_iff₀ v,mul_comm]
    exact (shell_bound _ _ _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left a.le) (norm_nonneg _))
  let y := f.mkContinuous 1 b
  refine ⟨NormedSpace.Dual.toWeakDual y,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact y.opNorm_le_bound zero_le_one b

theorem inner_value (L : Micro S) (k : ℕ) (a : 0 < r) (h : C(PairBox,ℝ)) :
    (innerLaw L k a).val h = (divisor L k r)⁻¹ * amount L (shell k*h) := rfl

theorem inner_spare (L : Micro S) (k : ℕ) (a : 0 < r) :
    1-(innerLaw L k a).val 1 = r / divisor L k r := by
  have u := divisor_pos L k a
  rw [inner_value,mul_one,inv_mul_eq_div,←div_self u.ne',←sub_div]
  congr 1
  exact add_sub_cancel_right _ _

theorem inner_exact (L : Micro S) (k : ℕ) (a : 0 < r) (h : C(PairBox,ℝ)) :
    r / (1-(innerLaw L k a).val 1) * (innerLaw L k a).val h = amount L (shell k*h) := by
  rw [inner_spare,div_div_cancel₀ a.ne',inner_value,mul_inv_cancel_left₀ (divisor_pos _ _ a).ne']

#print axioms XuGap.MagneticGrid.Recovered.shellForm
#print axioms XuGap.MagneticGrid.Recovered.shell_bound
#print axioms XuGap.MagneticGrid.Recovered.divisor
#print axioms XuGap.MagneticGrid.Recovered.divisor_pos
#print axioms XuGap.MagneticGrid.Recovered.innerLaw
#print axioms XuGap.MagneticGrid.Recovered.inner_value
#print axioms XuGap.MagneticGrid.Recovered.inner_spare
#print axioms XuGap.MagneticGrid.Recovered.inner_exact

end XuGap.MagneticGrid.Recovered
end
