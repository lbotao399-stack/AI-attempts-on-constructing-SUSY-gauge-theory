import PowerTrace.Path

/-! Compare the two normalized gauge probabilities on every measurable event. The denominator of the error bound is the larger partition. -/
namespace XuGap.PowerTrace
noncomputable section
open scoped BigOperators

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
variable (j : ℕ)
variable (lo : 2 ≤ n) (even : Even n)
open ActualU2GaugeMass MeasureTheory Filter
local notation "V" => BlockNoise.vacuum (n:=n) β
local notation "Z" => fun s => Complex.re (denominator (n:=n) β s)
local notation "law" => linkMeasure n
local notation "w" => fun A : Config n => density β A m v j
local notation "err" => fun A : Config n => remainder β A m v j

theorem event_estimate {a b x y d : ℝ} (u : 0 < x) (e : 0 ≤ a) (f : a ≤ x)
    (p : x ≤ y) (q : y - x ≤ d) (l : 0 ≤ b-a) (h : b-a ≤ y-x) :
    |b/y-a/x| ≤ d/y := by
  have v := u.trans_le p
  rw [div_sub_div _ _ v.ne' u.ne',abs_div,abs_of_pos (mul_pos v u)]
  apply (div_le_iff₀ (mul_pos v u)).mpr
  rw [← mul_assoc,div_mul_cancel₀ _ v.ne']
  have r := sub_nonneg.mpr p
  have s := mul_le_mul_of_nonneg_right (h.trans q) u.le
  have t := mul_le_mul_of_nonneg_right q u.le
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg l u.le,mul_nonneg (sub_nonneg.mpr f) r]
  · nlinarith [mul_nonneg e r]

local notation "total" => ∫ A, w A ∂law
local notation "base" => Z masslessTuning
local notation "start" => ∫ A, MassPair.density β A m v ∂law
include hm u hv h twice lo even

theorem variation (E : Set (Config n)) :
    |(∫ A in E, w A ∂law) / total - (∫ A in E, V masslessTuning A ∂law) / base| ≤
      (∫ A, err A ∂law) / total := by
  have a := density_int β m hm u v hv h twice j lo even
  have b := BlockNoise.vacuum_int (n:=n) β masslessTuning
  have c := BlockNoise.vacuum_total (n:=n) β masslessTuning
  have d := integral β m hm u v hv h twice j lo even
  have p (A : Config n) := BareBound.vacuum_nonneg β masslessTuning A lo even le_rfl zero_le_one
  have r (A : Config n) : 0 ≤ w A - V masslessTuning A :=
    sub_nonneg.mpr (bracket β A m hm u v hv h twice j lo even).1
  refine event_estimate (BareBound.zero_mass β lo even) (integral_nonneg p)
    ((setIntegral_le_integral b (Eventually.of_forall p)).trans_eq c)
    (sub_nonneg.mp d.1) d.2 ?_ ?_
  · rw [← integral_sub a.integrableOn b.integrableOn]
    exact integral_nonneg r
  · have s := setIntegral_le_integral (s:=E) (a.sub b) (Eventually.of_forall r)
    change (∫ A in E, w A - V masslessTuning A ∂law) ≤
      (∫ A, w A - V masslessTuning A ∂law) at s
    rwa [integral_sub a.integrableOn b.integrableOn,integral_sub a b,c] at s

theorem variation_rate (E : Set (Config n)) :
    |(∫ A in E, w A ∂law) / total - (∫ A in E, V masslessTuning A ∂law) / base| ≤
      (4/5:ℝ)^j * ((start - base) / base) := by
  have d := integral β m hm u v hv h twice j lo even
  have a := rate β m hm u v hv h twice j lo even
  rw [← mul_div_assoc]
  exact (variation β m hm u v hv h twice j lo even E).trans
    (div_le_div₀ ((d.1.trans d.2).trans a) a (BareBound.zero_mass β lo even) (sub_nonneg.mp d.1))

end

end
end XuGap.PowerTrace
#print axioms XuGap.PowerTrace.event_estimate
#print axioms XuGap.PowerTrace.variation
#print axioms XuGap.PowerTrace.variation_rate
