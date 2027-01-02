import MassRadius
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # A single positive-mass derivative controls the zero-free disk

The gauge law is fixed in the mass derivative. Coefficient integrability
and the common finite degree suffice to differentiate the integral.
-/
namespace Paper.Occupied
open Polynomial MeasureTheory Filter
open scoped Topology
noncomputable section

section Polynomial
variable (P : Polynomial ℝ)

private theorem slope_range {D : ℕ} (hd : P.natDegree ≤ D) (m : ℝ) :
    P.derivative.eval m =
      ∑ j ∈ Finset.range (D+1), P.coeff j * (j:ℝ) * m^(j-1) := by
  rw [derivative_eval,P.sum_over_range' _ _ (Nat.lt_succ_of_le hd)]
  simp

theorem mass_slope_tail (ha : ∀ j, 0 ≤ P.coeff j) {m : ℝ} (hm : 0 ≤ m) :
    P.eval m - P.eval 0 ≤ m * P.derivative.eval m := by
  rw [eval_eq_sum_range m,eval_eq_sum_range (p:=P) 0,slope_range P le_rfl,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  cases j with
  | zero => simp
  | succ j =>
    have hj : (1:ℝ) ≤ ↑(j+1 : ℕ) := by exact_mod_cast Nat.succ_pos j
    rw [zero_pow (Nat.succ_ne_zero _),mul_zero,sub_zero,Nat.succ_sub_one]
    calc
      _ ≤ P.coeff (j+1) * m^(j+1) * ↑(j+1 : ℕ) :=
        le_mul_of_one_le_right (mul_nonneg (ha _) (pow_nonneg hm _)) hj
      _ = _ := by rw [pow_succ]; ring

theorem mass_slope_bound (ha : ∀ j, 0 ≤ P.coeff j) {m : ℝ} (hm : 0 ≤ m)
    (hs : 2 * m * P.derivative.eval m ≤ P.eval m) :
    P.eval m ≤ 2 * P.eval 0 := by
  linarith only [mass_slope_tail P ha hm,hs]

theorem mass_slope_real_pos (ha : ∀ j, 0 ≤ P.coeff j) {m : ℝ} (hm : 0 < m)
    (h0 : 0 < P.eval 0) (hs : 2 * m * P.derivative.eval m ≤ P.eval m)
    (z : ℂ) (hz : ‖z‖ < m) : 0 < (P.eval₂ (algebraMap ℝ ℂ) z).re := by
  have ht := mass_real_part_lower P ha (mass_slope_bound P ha hm.le hs) z hz.le
  have hp : 0 < m - (2 - 1) * ‖z‖ := by linarith only [hz]
  exact pos_of_mul_pos_right ((mul_pos hp h0).trans_le ht) hm.le

/-- The converse uses the slope at a smaller positive mass. -/
theorem mass_slope_small (ha : ∀ j, 0 ≤ P.coeff j) {t m : ℝ} (ht : 0 ≤ t) (h : 2*t ≤ m) :
    m * P.derivative.eval t ≤ P.eval m - P.eval 0 := by
  have hm : 0 ≤ m := by linarith
  have hb (j : ℕ) : ((j:ℝ)+1) * t^j ≤ m^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      calc
        _ ≤ (2*((j:ℝ)+1)) * t^(j+1) :=
          mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ ↑j)]) (by positivity)
        _ = (((j:ℝ)+1)*t^j) * (2*t) := by rw [pow_succ]; ring
        _ ≤ m^j * m := mul_le_mul ih h (by positivity) (by positivity)
        _ = m^(j+1) := (pow_succ _ _).symm
  rw [eval_eq_sum_range m,eval_eq_sum_range (p:=P) 0,slope_range P le_rfl,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  cases j with
  | zero => simp
  | succ j =>
    rw [zero_pow (Nat.succ_ne_zero _),mul_zero,sub_zero,Nat.succ_sub_one,Nat.cast_succ]
    calc
      _ = P.coeff (j+1) * (((j:ℝ)+1)*t^j) * m := by ring
      _ ≤ P.coeff (j+1) * m^j * m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb j) (ha _)) hm
      _ = _ := by rw [pow_succ,mul_assoc]

theorem mass_slope_of_bound (ha : ∀ j, 0 ≤ P.coeff j) {m t B : ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (h : 2*t ≤ m) (hb : 2*B*t ≤ m)
    (hv : P.eval m ≤ B * P.eval 0) :
    2*t*P.derivative.eval t ≤ P.eval t := by
  have h0 : 0 ≤ P.eval 0 := by rw [← coeff_zero_eq_eval_zero]; exact ha 0
  have hmin : P.eval 0 ≤ P.eval t := by
    rw [eval_eq_sum_range t,Finset.sum_range_succ',pow_zero,mul_one,coeff_zero_eq_eval_zero]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
      mul_nonneg (ha _) (pow_nonneg ht _))
  have hd := (mass_slope_small P ha ht h).trans ((sub_le_self _ h0).trans hv)
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = 2*t*(m * P.derivative.eval t) := by ring
    _ ≤ 2*t*(B * P.eval 0) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (2*B*t) * P.eval 0 := by ring
    _ ≤ m * P.eval 0 := mul_le_mul_of_nonneg_right hb h0
    _ ≤ m * P.eval t := mul_le_mul_of_nonneg_left hmin hm.le

end Polynomial

section Law
variable {N : ℕ+} (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]

/-- The unnormalized one-point function, mode by mode, using one spectrum
for every positive mass. Zero modes contribute one to the sum. -/
theorem massPoly_slope_spectrum (U : GaugeField N) (hu : Regular U) :
    ∃ d : Component N → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i, d i ≤ 1) ∧
      (∀ t : ℝ, (massPoly cut U).eval t ^ 4 = ∏ i, (d i + (1-d i)*t^2)) ∧
      ∀ m : ℝ, 0 < m →
        2 * m * (massPoly cut U).derivative.eval m =
          (massPoly cut U).eval m * ∑ i, (1-d i)*m^2 / (d i + (1-d i)*m^2) := by
  obtain ⟨d,hd0,hd1,e⟩ := mass_spectrum cut U hu
  let P := massPoly cut U
  let F := fun (i : Component N) (t : ℝ) => d i + (1-d i)*t^2
  have he (t : ℝ) : P.eval t ^ 4 = ∏ i, F i t := by
    rw [show P.eval t = _ from massPoly_eval cut U t]
    exact e t
  refine ⟨d,hd0,hd1,he,?_⟩
  intro m hm
  have hf (i : Component N) : HasDerivAt (F i) ((1-d i)*(2*m)) m := by
    simpa [F] using (((hasDerivAt_id' m).pow 2).const_mul (1-d i)).const_add (d i)
  have hn (i : Component N) (_ : i ∈ Finset.univ) : F i m ≠ 0 := by
    unfold F
    rcases (hd0 i).eq_or_lt with h | h
    · rw [← h]
      positivity
    exact (add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr (hd1 i)) (sq_nonneg m))).ne'
  have hp : P.eval m ≠ 0 := by
    intro h
    have hprod : (∏ i, F i m) ≠ 0 := Finset.prod_ne_zero_iff.mpr hn
    rw [← he m,h,zero_pow (by decide : 4 ≠ 0)] at hprod
    exact hprod rfl
  rw [mul_comm ((massPoly cut U).eval m),← div_eq_iff hp]
  calc
    _ = m / 2 * logDeriv (fun t => P.eval t ^ 4) m := by
      rw [logDeriv_fun_pow (P.hasDerivAt m).differentiableAt 4,logDeriv_apply,
        (P.hasDerivAt m).deriv]
      unfold P
      push_cast
      ring
    _ = _ := by
      rw [funext he,logDeriv_prod hn (fun i _ => (hf i).differentiableAt),Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [logDeriv_apply,(hf i).deriv]
      unfold F
      ring

private theorem slope_coeff (μ : Measure (GaugeField (N*2))) (j : ℕ)
    (hj : j ∈ Finset.range (6*N.val^4+1)) :
    (massVacuum cut μ).coeff j = massCoeff cut μ j := by
  rw [massVacuum,finsetSum_coeff,Finset.sum_eq_single_of_mem j hj,coeff_C_mul_X_pow,if_pos rfl]
  intro i _ hi
  simp [Ne.symm hi]

variable (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))
include h

theorem massPoly_slope_integrable (m : ℝ) :
    Integrable (fun U => (massPoly cut (fermionLinks U)).derivative.eval m) μ := by
  let f := fun j (U : GaugeField (N*2)) =>
    (massPoly cut (fermionLinks U)).coeff j * (j:ℝ) * m^(j-1)
  have hi (j : ℕ) : Integrable (f j) μ :=
    ((massCoeff_integrable cut h j).mul_const _).mul_const _
  refine (integrable_finsetSum (Finset.range (6*N.val^4+1)) (fun j _ => hi j)).congr ?_
  filter_upwards [h] with U hu
  exact (slope_range _ (mass_degree cut _ hu (massPoly_eval cut _)) m).symm

theorem massVacuum_slope_integral (m : ℝ) :
    (massVacuum cut μ).derivative.eval m =
      ∫ U, (massPoly cut (fermionLinks U)).derivative.eval m ∂μ := by
  let f := fun j (U : GaugeField (N*2)) =>
    (massPoly cut (fermionLinks U)).coeff j * (j:ℝ) * m^(j-1)
  have hi (j : ℕ) : Integrable (f j) μ :=
    ((massCoeff_integrable cut h j).mul_const _).mul_const _
  have he : (∫ U, (massPoly cut (fermionLinks U)).derivative.eval m ∂μ) =
      ∫ U, ∑ j ∈ Finset.range (6*N.val^4+1), f j U ∂μ := by
    apply integral_congr_ae
    filter_upwards [h] with U hu
    exact slope_range _ (mass_degree cut _ hu (massPoly_eval cut _)) m
  rw [he,integral_finsetSum _ (fun j _ => hi j),slope_range _ (massVacuum_degree cut μ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold f
  rw [slope_coeff cut μ j hj,integral_mul_const,integral_mul_const]
  rfl

theorem massPartition_hasDerivAt {m : ℝ} (hm : 0 < m) :
    HasDerivAt (massPartition cut μ) ((massVacuum cut μ).derivative.eval m) m := by
  refine ((massVacuum cut μ).hasDerivAt m).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hm] with t ht
  exact (massVacuum_eval cut h ht.le).symm

theorem massPartition_deriv_integral {m : ℝ} (hm : 0 < m) :
    _root_.deriv (massPartition cut μ) m =
      ∫ U, (massPoly cut (fermionLinks U)).derivative.eval m ∂μ := by
  rw [(massPartition_hasDerivAt cut h hm).deriv,massVacuum_slope_integral cut h]

theorem massPartition_slope_tail {m : ℝ} (hm : 0 < m) :
    massPartition cut μ m - massPartition cut μ 0 ≤ m * _root_.deriv (massPartition cut μ) m := by
  rw [(massPartition_hasDerivAt cut h hm).deriv,← massVacuum_eval cut h hm.le,
    ← massVacuum_eval cut h le_rfl]
  exact mass_slope_tail _ (massVacuum_nonneg cut h) hm.le

theorem mass_ratio_of_slope (h0 : 0 < massPartition cut μ 0) {m : ℝ} (hm : 0 < m)
    (hs : 2 * m * _root_.deriv (massPartition cut μ) m ≤ massPartition cut μ m) :
    massPartition cut μ m / massPartition cut μ 0 ≤ 2 := by
  apply (div_le_iff₀ h0).mpr
  linarith only [massPartition_slope_tail cut h hm, hs]

theorem mass_disk_of_slope (h0 : 0 < massPartition cut μ 0) {m : ℝ} (hm : 0 < m)
    (hs : 2 * m * _root_.deriv (massPartition cut μ) m ≤ massPartition cut μ m) :
    ∀ z : ℂ, ‖z‖ < m → (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0 := by
  intro z hz he
  have hp := mass_slope_real_pos (massVacuum cut μ) (massVacuum_nonneg cut h) hm
    (by rwa [massVacuum_eval cut h le_rfl])
    (by rwa [← (massPartition_hasDerivAt cut h hm).deriv,massVacuum_eval cut h hm.le]) z hz
  rw [he,Complex.zero_re] at hp
  exact lt_irrefl _ hp

/-- A strictly positive massive normalization alone suffices. -/
theorem mass_slope_criterion {m : ℝ} (hm : 0 < m) (hpos : 0 < massPartition cut μ m)
    (hs : 2 * m * (∫ U, (massPoly cut (fermionLinks U)).derivative.eval m ∂μ) ≤
      massPartition cut μ m) :
    0 < massPartition cut μ 0 ∧ massPartition cut μ m / massPartition cut μ 0 ≤ 2 ∧
      ∀ z : ℂ, ‖z‖ < m → (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0 := by
  rw [← massPartition_deriv_integral cut h hm] at hs
  have h0 : 0 < massPartition cut μ 0 := by
    linarith only [massPartition_slope_tail cut h hm,hpos,hs]
  exact ⟨h0,mass_ratio_of_slope cut h h0 hm hs,mass_disk_of_slope cut h h0 hm hs⟩

theorem mass_slope_of_power_disk (h0 : 0 < massPartition cut μ 0)
    (hn : 6 ≤ N.val) (he : 2 * Real.exp 1 ≤ (N.val:ℝ)) {b : ℕ}
    (hz : ∀ z : ℂ, ‖z‖ < ((N.val:ℝ)^b)⁻¹ →
      (massVacuum cut μ).eval₂ (algebraMap ℝ ℂ) z ≠ 0) :
    let t := ((N.val:ℝ)^(b+6))⁻¹
    2 * t * _root_.deriv (massPartition cut μ) t ≤ massPartition cut μ t := by
  intro t
  let m := ((N.val:ℝ)^(b+5))⁻¹
  have hm : 0 < m := (inverse_power_mass N (b+5)).1
  have ht : 0 < t := (inverse_power_mass N (b+6)).1
  have hs (c : ℝ) (hc : c ≤ (N.val:ℝ)) : c * t ≤ m := by
    have hN : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
    change c * ((N.val:ℝ)^(b+5+1))⁻¹ ≤ ((N.val:ℝ)^(b+5))⁻¹
    rw [mul_inv_le_iff₀ (by positivity),pow_succ _ (b+5),← mul_assoc,
      inv_mul_cancel₀ (by positivity),one_mul]
    exact hc
  have hv : massPartition cut μ m ≤ Real.exp 1 * massPartition cut μ 0 :=
    (div_le_iff₀ h0).mp (mass_ratio_of_power_disk cut h h0 hn hz)
  rw [(massPartition_hasDerivAt cut h ht).deriv,← massVacuum_eval cut h ht.le]
  refine mass_slope_of_bound _ (massVacuum_nonneg cut h) hm ht.le
    (hs 2 (by exact_mod_cast (show 2 ≤ N.val by omega))) (hs _ he) ?_
  rwa [massVacuum_eval cut h hm.le,massVacuum_eval cut h le_rfl]

end Law

/-- A one-point derivative test at inverse power mass is equivalent,
up to changing the power, to the integrated zero-free power disk. -/
theorem mass_slope_disk_iff (n : ℕ → ℕ+) (hn : Tendsto (fun j => (n j).val) atTop atTop)
    (cut : ∀ j, Lattice (n j)) (μ : ∀ j, Measure (GaugeField (n j * 2)))
    [∀ j, IsFiniteMeasure (μ j)] (h : ∀ᶠ j in atTop, ∀ᵐ U ∂μ j, Regular (fermionLinks U))
    (h0 : ∀ᶠ j in atTop, 0 < massPartition (cut j) (μ j) 0) :
    (∃ b : ℕ, ∀ᶠ j in atTop,
      let t := (((n j).val:ℝ)^b)⁻¹
      2 * t * _root_.deriv (massPartition (cut j) (μ j)) t ≤ massPartition (cut j) (μ j) t) ↔
    (∃ b : ℕ, ∀ᶠ j in atTop, ∀ z : ℂ, ‖z‖ < (((n j).val:ℝ)^b)⁻¹ →
      (massVacuum (cut j) (μ j)).eval₂ (algebraMap ℝ ℂ) z ≠ 0) := by
  constructor
  · rintro ⟨b,hs⟩
    refine ⟨b,?_⟩
    filter_upwards [h,h0,hs] with j hj hj0 hjs
    exact mass_disk_of_slope (cut j) hj hj0 (inverse_power_mass (n j) b).1 hjs
  rintro ⟨b,hz⟩
  have ht : Tendsto (fun j => ((n j).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  refine ⟨b+6,?_⟩
  filter_upwards [h,h0,hz,hn.eventually (eventually_ge_atTop 6),
    ht.eventually (eventually_ge_atTop (2 * Real.exp 1))] with j hj hj0 hjz hjn hje
  exact mass_slope_of_power_disk (cut j) hj hj0 hjn hje hjz

end
end Paper.Occupied
