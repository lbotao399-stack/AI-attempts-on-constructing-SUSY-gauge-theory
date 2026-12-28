import LocalBounds.WeightedDomain

/-!
# A bounded parameter for an arbitrary translated point form

Divide the (j,k) energy block by ((1+j)(1+k))^(order+3). A first
translation derivative costs one power. Two powers in each index
remain for absolute summability, also for that derivative.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest) (n : ℕ)
local notation "OpH" => H →L[ℂ] H

def Compose.tableWeight (n : ℕ) (p : ℕ × ℕ) :=
  (((1+(p.1:ℝ))*(1+(p.2:ℝ)))^n)⁻¹

def Compose.tableBound (p : ℕ × ℕ) := (1 / (1+(p.1:ℝ))^2) * (1 / (1+(p.2:ℝ))^2)

theorem Compose.table_summable : Summable tableBound := by
  have h : Summable (fun i : ℕ => 1 / (1+(i:ℝ))^2) := by
    refine summable_of_sum_range_le (c := 2) (fun _ => by positivity) ?_
    intro k
    simpa only [one_mul,mul_one] using XuGap.band_series (C:=1) zero_le_one k
  exact h.mul_of_nonneg h (fun _ => by positivity) (fun _ => by positivity)

theorem Compose.table_weight_bound (n : ℕ) (p : ℕ × ℕ) :
    tableWeight (n+3) p * (Chart.cap p.1 p.2)^(n+1) ≤ tableBound p := by
  let r := (1+(p.1:ℝ))*(1+(p.2:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hc : Chart.cap p.1 p.2 ≤ r := by
    unfold Chart.cap r
    nlinarith [Nat.cast_nonneg (α:=ℝ) p.1,Nat.cast_nonneg (α:=ℝ) p.2]
  change (r^(n+3))⁻¹ * _ ≤ _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Chart.cap_pos _ _).le hc (n+1)) (by positivity : 0 ≤ (r^(n+3))⁻¹)).trans_eq ?_
  rw [show n + 3 = n + 1 + 2 by omega,pow_add r (n+1),mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (by positivity),mul_one]
  simp only [r,tableBound,mul_pow,mul_inv_rev,one_div]
  ring

theorem Compose.table_weigh {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} {p : ℕ × ℕ} {C : ℝ} (hc : 0 ≤ C) {V : Y}
    (h : ‖V‖ ≤ C * (Chart.cap p.1 p.2)^(n+1)) :
    ‖tableWeight (n+3) p • V‖ ≤ C * tableBound p := by
  rw [norm_smul,Real.norm_of_nonneg (by unfold tableWeight; positivity :
    0 ≤ tableWeight (n+3) p)]
  refine (mul_le_mul_of_nonneg_left h (by unfold tableWeight; positivity)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (table_weight_bound n p) hc

def Compose.tableTerm (m : Motion s) (A : Point s) (x : Spacetime) (p : ℕ × ℕ) : OpH :=
  tableWeight (A.order+3) p • Chart.spacetime.matrix m A p.1 p.2 x

def Compose.tableValue (m : Motion s) (A : Point s) (x : Spacetime) : OpH :=
  ∑' p, tableTerm m A x p

theorem Compose.table_sum (m : Motion s) (x : Spacetime) :
    Summable (tableTerm m A x) := by
  refine Summable.of_norm_bounded _ (table_summable.mul_left (Chart.cost A)) ?_
  intro p
  refine table_weigh (Chart.cost_nonneg A) ((Chart.spacetime.point m A p.1 p.2 x).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by linarith [Nat.cast_nonneg (α:=ℝ) p.1,Nat.cast_nonneg (α:=ℝ) p.2])
    (Nat.le_succ _)) (Chart.cost_nonneg A)

theorem Compose.table_isolate (m : Motion s) (x : Spacetime) {j k : ℕ} {u v : D}
    (hu : u ∈ s.shell j) (hv : v ∈ s.shell k) :
    ⟪(u:H),tableValue m A x v⟫_ℂ = ⟪(u:H),tableTerm m A x (j,k) v⟫_ℂ := by
  let L : (OpH) →L[ℂ] ℂ := (innerSL ℂ (u:H)).comp (ContinuousLinearMap.apply ℂ H (v:H))
  change L (∑' p, tableTerm m A x p) = L (tableTerm m A x (j,k))
  rw [L.map_tsum (table_sum A m x)]
  refine tsum_eq_single (j,k) ?_
  rintro ⟨a,b⟩ h
  change ⟪(u:H),tableTerm m A x (a,b) v⟫_ℂ = 0
  rw [tableTerm,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right]
  simp only [Chart.matrix,ContinuousLinearMap.mul_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left,s.panel_self]
  by_cases ha : a = j
  · have hb : b ≠ k := fun hb => h (Prod.ext ha hb)
    have zero : s.panel b v = 0 := by
      rw [← s.in_shell.mp hv,← ContinuousLinearMap.mul_apply,s.disjoint hb]
      rfl
    rw [zero,map_zero,inner_zero_right,mul_zero]
  · have zero : s.panel a u = 0 := by
      rw [← s.in_shell.mp hu,← ContinuousLinearMap.mul_apply,s.disjoint ha]
      rfl
    rw [zero,inner_zero_left,mul_zero]

theorem Compose.table_shell (m : Motion s) (x : Spacetime) {j k : ℕ} {u v : D}
    (hu : u ∈ s.shell j) (hv : v ∈ s.shell k) :
    ⟪energyWeight s (A.order+3) u,tableValue m A x (energyWeight s (A.order+3) v)⟫_ℂ =
      A.form (m.move x u) (m.move x v) := by
  rw [weight_shell _ hu,weight_shell _ hv,← Complex.coe_smul,← Complex.coe_smul,
    map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    table_isolate A m x hu hv,tableTerm,ContinuousLinearMap.smul_apply,← Complex.coe_smul,
    inner_smul_right,Chart.shell_orbit Chart.spacetime m A hu hv]
  simp only [tableWeight,Chart.spacetime,id_eq]
  rw [← mul_assoc,← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,← mul_pow,
    mul_inv_cancel₀ (by positivity),Complex.ofReal_one,one_mul]

#print axioms XuGap.Compose.table_summable
#print axioms XuGap.Compose.table_weight_bound
#print axioms XuGap.Compose.table_weigh
#print axioms XuGap.Compose.table_sum
#print axioms XuGap.Compose.table_isolate
#print axioms XuGap.Compose.table_shell
end XuGap
