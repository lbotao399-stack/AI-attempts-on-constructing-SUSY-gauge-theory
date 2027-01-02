import TargetHeat
import HeatAllOrders
import MinorOverlap

/-! # The error in the massless Grassmann kernel at the common heat time

The comparison mass occurs only in the cost per pair of inserted generators.
The kernel being approximated and its heat replacement both have zero mass.
The counting bound uses all ordered pairs of components, including coincident
indices, and requires no antisymmetry of the error.
-/
namespace Paper.Occupied
open YM.CF Reflection
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- Heat kernel minus overlap kernel, in the original gluino convention. -/
def minorHeatError (cut : Lattice N) (U : GaugeField (N*2)) (u : ℝ) : FieldOp N :=
  onSpin chargeConj * ((1/2:ℝ) • (1 + onSpin gammaFive *
    cfc (fun x : ℝ => Real.tanh (u*x/2)) (hermitianWilson cut (fermionLinks U))) -
    overlap cut (fermionLinks U))

theorem minor_heat_error_norm (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) {u : ℝ} (hu : 0 ≤ u) :
    ‖minorHeatError cut U u‖ ≤ Real.exp (-u * Real.sqrt (1/2)) := by
  have hc (D : FieldOp N) : ‖onSpin chargeConj * D‖ = ‖D‖ := by
    have e := congrArg (fun A : FieldOp N => Real.sqrt ‖A‖) (charge_gram D)
    simpa only [CStarRing.norm_star_mul_self,Real.sqrt_mul_self (norm_nonneg _)] using e
  rw [minorHeatError,hc]
  simpa only [Complex.ofReal_zero,zero_smul,zero_add,abs_zero] using fine_kernel_bound cut U h hu 0

/-- A uniform bound for the total entrywise error in a single pair. -/
theorem minor_schedule_bound (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) (p b : ℕ) {m : ℝ} (hm : 0 < m)
    (hb : m⁻¹ ≤ (N.val:ℝ)^b) (hp : ((p+b+9 : ℕ):ℝ) ≤ Real.log (N.val:ℝ)) :
    let u := 8 * Real.log (N.val:ℝ) ^ 2
    (1/2:ℝ) * (∑ i, ∑ j, ‖minorHeatError cut U u i j‖) * ((Real.sqrt m)⁻¹)^2 ≤
      72 / (N.val:ℝ)^(p+1) := by
  intro u
  have hx : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have hn := zero_lt_one.trans_le hx
  have hu : 0 ≤ u := by unfold u; positivity
  have he : ‖minorHeatError cut U u‖ ≤ ((N.val:ℝ)^(p+b+9))⁻¹ :=
    (minor_heat_error_norm cut U h hu).trans (squared_log_decay hx (p+b+9) hp).1
  have hc : (Fintype.card (Component N) : ℝ) = 12 * (N.val:ℝ)^4 := by
    simp only [Component,Lattice,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    push_cast
    ring
  have hs : (∑ i, ∑ j, ‖minorHeatError cut U u i j‖) ≤
      12 * (N.val:ℝ)^4 * (12 * (N.val:ℝ)^4 * ((N.val:ℝ)^(p+b+9))⁻¹) := by
    calc
      _ ≤ ∑ _i : Component N, ∑ _j : Component N, ((N.val:ℝ)^(p+b+9))⁻¹ := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (norm_entry (minorHeatError cut U u) i j).trans he
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
  rw [inv_pow,Real.sq_sqrt hm.le]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1/2))
    hb (inv_nonneg.mpr hm.le) (by positivity)).trans ?_
  rw [pow_add,pow_add,pow_succ]
  exact le_of_eq (by field_simp; ring)

/-- The logarithmic threshold already controls the exponential remainder. -/
theorem minor_schedule_exp_bound (cut : Lattice N) (U : GaugeField (N*2))
    (h : Regular (fermionLinks U)) (p b : ℕ) {m : ℝ} (hm : 0 < m)
    (hb : m⁻¹ ≤ (N.val:ℝ)^b) (hp : ((p+b+9 : ℕ):ℝ) ≤ Real.log (N.val:ℝ)) :
    let u := 8 * Real.log (N.val:ℝ) ^ 2
    Real.exp ((1/2:ℝ) * (∑ i, ∑ j, ‖minorHeatError cut U u i j‖) *
      ((Real.sqrt m)⁻¹)^2) - 1 ≤ 144 / (N.val:ℝ)^(p+1) := by
  intro u
  have hx : (1:ℝ) ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have hn := zero_lt_one.trans_le hx
  have hl : (9 : ℝ) ≤ Real.log (N.val:ℝ) := by
    refine le_trans ?_ hp
    push_cast
    exact le_add_of_nonneg_left (by positivity)
  have hpow : (72:ℝ) ≤ (N.val:ℝ)^(p+1) := by
    calc
      72 ≤ (2:ℝ)^9 := by norm_num
      _ ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.add_one_le_exp 1]) _
      _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (N.val:ℝ) := (Real.le_log_iff_exp_le hn).mp hl
      _ ≤ _ := by rw [pow_succ]; exact le_mul_of_one_le_left hn.le (one_le_pow₀ hx)
  have hs := minor_schedule_bound cut U h p b hm hb hp
  refine (sub_le_sub (Real.exp_le_exp.mpr hs) (le_refl (1:ℝ))).trans ?_
  have ht : |72 / (N.val:ℝ)^(p+1)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact hpow
  refine ((le_abs_self _).trans (Real.abs_exp_sub_one_le ht)).trans ?_
  rw [abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

end
end Paper.Occupied
