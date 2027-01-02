import PowerTrace.Word

/-! Compare the determinant increment with the full residual trace, without a factor counting modes. -/
namespace XuGap.PowerTrace
noncomputable section
open scoped BigOperators

section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ)

omit [Fintype ι] in
theorem expand (s : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) :
    1 + (∑ i ∈ s, f i) / 4 ≤ ∏ i ∈ s, (1 + f i / 4) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s a ih =>
    rw [Finset.sum_insert a,Finset.prod_insert a]
    have d : 0 ≤ ∑ k ∈ s, f k := Finset.sum_nonneg (fun k _ => h k)
    exact le_trans (by nlinarith [mul_nonneg (h i) d])
      (mul_le_mul_of_nonneg_left ih (by have := h i; positivity))

variable [Nonempty ι] (hX : X.IsHermitian) (hx : ‖X‖ ≤ 1) (j : ℕ)

def increment := 1 + (1/4:ℂ) • residual (X^2) j

include hX hx in
theorem increase :
    1 ≤ (increment X j).det.re ∧
    1 + (Matrix.trace (residual (X^2) j)).re / 4 ≤ (increment X j).det.re := by
  unfold increment
  rw [diagonalize X hX,residual_spectral,quarter,← one hX.eigenvectorUnitary,add,
    trace_along,det_along,Complex.ofReal_re]
  have e (i : ι) := (unit (interval X hX hx i) j).1
  exact ⟨Finset.one_le_prod (fun i _ => le_add_of_nonneg_right (by have := e i; positivity)),
    expand _ _ e⟩

include hX hx in
theorem incremental :
    (correction (X^2) (j+1)).det.re =
      (correction (X^2) j).det.re * (increment X j).det.re := by
  have d : correction (X^2) (j+1) = correction (X^2) j * increment X j := rfl
  rw [d,Matrix.det_mul,(det_bounds X hX hx j).1,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem discount {x y z t r : ℝ} (a : 0 ≤ x) (b : 0 ≤ z)
    (d : 1 ≤ r) (e : 1+t/4 ≤ r) (p : z*r = y) (q : y-x ≤ y*t) :
    z-x ≤ 4/5*(y-x) := by
  have s : z-x ≤ z*t := by
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le d)
    rw [sub_mul,p,mul_right_comm z t r,p]
    exact (sub_le_sub_left (le_mul_of_one_le_right a d) y).trans q
  nlinarith [mul_le_mul_of_nonneg_left e b]

end

/-! For every field on the support the actual Pfaffian error contracts by four fifths at each step. The rate is independent of the lattice side and the masses. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
open MassPair (green filtered deficit transform comparison Form)
variable (v : ℝ) (hv : 0 < v) (h : v ≤ 1) (twice : v^2 = 2*m^2)
local notation "N" => massive U v
local notation "K" => green U m
local notation "X" => deficit U m
local notation "G" => filtered U m v
variable (j : ℕ)
local notation "B" => correction (X^2) j
local notation "R" => transform U m v
local notation "T" => adjusted U m v j
local notation "H" => kinetic U m v j
variable (lo : 2 ≤ n) (even : Even n)
local notation "p" => fun t => Complex.re (vacuum U t)
local notation "P" => comparison U m v
local notation "Q" => improved U m v j

theorem initial : improved U m v 0 = P := by
  simp [improved,correction]

include g hm u hv h twice lo even

theorem decrease :
    improved U m v (j+1) - p masslessTuning ≤ 4/5 * (Q - p masslessTuning) := by
  have hX := MassPair.hermitian U m
  have hx := MassPair.defect_norm β U g m hm u
  have a := increase _ hX hx j
  have b := MassPair.trace_bound H (reduced β U g m hm u v twice j)
  rw [gram_det β U g m hm u v hv h j even,gram β U g m hm u v twice,sub_sub_cancel] at b
  have c := actual_pointwise_massless_nonnegative ⟨n,lo,even⟩ β U g
  have d := positive β U g m hm u v hv h j lo even
  apply discount c (positive β U g m hm u v hv h (j+1) lo even).le a.1 a.2
  · have z := (zero_lt_one.trans_le a.1).ne'
    rw [improved,improved,incremental _ hX hx,← div_div]
    exact div_mul_cancel₀ _ z
  · exact (MassPair.scalar c d b.1 b.2).2.trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) d.le)

theorem geometric : Q - p masslessTuning ≤
    (4/5:ℝ)^j * (P - p masslessTuning) := by
  induction j with
  | zero => simp [initial]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact (decrease β U g m hm u v hv h twice j lo even).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem uniform :
    |Q - p masslessTuning| ≤ (4/5:ℝ)^j := by
  rw [abs_of_nonneg (sandwich β U g m hm u v hv h twice j lo even).1]
  refine (geometric β U g m hm u v hv h twice j lo even).trans
    (mul_le_of_le_one_right (by positivity) ?_)
  exact (sub_le_self _ (actual_pointwise_massless_nonnegative ⟨n,lo,even⟩ β U g)).trans
    ((MassPair.upper β U g m hm u v hv h twice lo even).trans
      ((Complex.re_le_norm _).trans (OrderedBound.empty U m (by rwa [abs_of_pos hm]))))

theorem limit : Filter.Tendsto (improved U m v) Filter.atTop (nhds (p masslessTuning)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 4/5 by norm_num) (by norm_num))
  intro i
  rw [Real.norm_eq_abs]
  exact uniform β U g m hm u v hv h twice i lo even

end

end
end XuGap.PowerTrace
#print axioms XuGap.PowerTrace.expand
#print axioms XuGap.PowerTrace.increment
#print axioms XuGap.PowerTrace.increase
#print axioms XuGap.PowerTrace.incremental
#print axioms XuGap.PowerTrace.discount
#print axioms XuGap.PowerTrace.initial
#print axioms XuGap.PowerTrace.decrease
#print axioms XuGap.PowerTrace.geometric
#print axioms XuGap.PowerTrace.uniform
#print axioms XuGap.PowerTrace.limit
