import XuGap.Sprint09NativeNear
import XuGap.Sprint09Puncture
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
A bound for every cutoff, and an atom-insensitive limit at each fixed cutoff.
Uniformity in the lattice size is deliberately not inferred from this limit.
-/
namespace XuGap.Sprint09
noncomputable section
open Finset Filter MeasureTheory ActualFiniteSU2OverlapU01
open scoped Classical ENNReal Topology

variable {n : ℕ} [NeZero n]

theorem bump_bounds (u : ActualFiniteSU2OverlapU01.Mat2) : cutoffBump u ∈ Set.Icc (0:ℝ) 1 := by
  unfold cutoffBump
  split
  next h =>
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (inv_nonneg.mpr (sub_nonneg.mpr h.le)))⟩
  next => exact ⟨le_rfl, zero_le_one⟩

theorem collar_bounds (u : ActualFiniteSU2OverlapU01.Mat2) : collar u ∈ Set.Icc (0:ℝ) 1 := by
  let f := fun v : SU2 => cutoffBump (fundamental v) * cutoffBump (star u * fundamental v)
  have hl : ∀ v, 0 ≤ f v := fun _ => mul_nonneg (bump_bounds _).1 (bump_bounds _).1
  have hr : ∀ v, f v ≤ 1 := fun _ =>
    mul_le_one₀ (bump_bounds _).2 (bump_bounds _).1 (bump_bounds _).2
  refine ⟨integral_nonneg hl, ?_⟩
  have h := integral_mono_of_nonneg (μ := gaugeHaar) (f := f)
    (Eventually.of_forall hl) (integrable_const (1:ℝ)) (Eventually.of_forall hr)
  simpa [integral_const, Measure.real, f, collar] using h

theorem plaquette_trace (U : Config n) (x : Site n) (μ ν : Fin 4) :
    |traceReal (plaquette U x μ ν)| ≤ 2 := by
  let V : ActualSU2HaarU01.U2 := (U (x,μ)).val * (U (advance x μ,ν)).val *
    (U (advance x ν,μ)).val⁻¹ * (U (x,ν)).val⁻¹
  change |traceReal V.val| ≤ 2
  simp only [traceReal, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re]
  exact (abs_add_le _ _).trans (by
    linarith only [(Complex.abs_re_le_norm (V.val 0 0)).trans
      (ActualSU2HaarU01.unitary_entry_norm V 0 0),
      (Complex.abs_re_le_norm (V.val 1 1)).trans (ActualSU2HaarU01.unitary_entry_norm V 1 1)])

theorem weight_bounds (β : ℝ) (U : Config n) (x : Site n) (μ ν : Fin 4) :
    (if μ < ν then plaquetteWeight β (plaquette U x μ ν) else 1) ∈
      Set.Icc (0:ℝ) (Real.exp |β|) := by
  split
  · unfold plaquetteWeight
    refine ⟨mul_nonneg (Real.exp_pos _).le (collar_bounds _).1, ?_⟩
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (collar_bounds _).2).trans ?_
    apply Real.exp_le_exp.mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left (plaquette_trace U x μ ν) (by positivity :
      0 ≤ |β| / 2)).trans_eq (by ring)
  · exact ⟨zero_le_one, Real.one_le_exp_iff.mpr (abs_nonneg _)⟩

def bareCap (n : ℕ) (β : ℝ) : ℝ :=
  ∏ _x : Site n, ∏ _μ : Fin 4, ∏ _ν : Fin 4, Real.exp |β|

theorem density_cap (β : ℝ) (U : Config n) : gaugeDensity β U ≤ bareCap n β := by
  unfold gaugeDensity bareCap
  refine prod_le_prod (fun x _ => prod_nonneg fun μ _ =>
    prod_nonneg fun ν _ => (weight_bounds β U x μ ν).1) ?_
  intro x _
  refine prod_le_prod (fun μ _ => prod_nonneg fun ν _ => (weight_bounds β U x μ ν).1) ?_
  intro μ _
  exact prod_le_prod (fun ν _ => (weight_bounds β U x μ ν).1)
    (fun ν _ => (weight_bounds β U x μ ν).2)

theorem density_sq_cap (β q : ℝ) (U : Config n) :
    (q * rootDensity β U)^2 ≤ q^2 * bareCap n β := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg q)
  unfold rootDensity
  split
  · rw [Real.sq_sqrt (original_density_nonneg β U)]
    exact density_cap β U
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact (original_density_nonneg β U).trans (density_cap β U)

def outerMark (a δ κ β q : ℝ) (G : Finset ℝ) (U : Config n) : ℝ :=
  selected (fringe (fineSpectrum U) (grid a δ G) κ) (q * rootDensity β U) (fineSpectrum U)

theorem native_punctured (a δ β : ℝ) {κ q : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1/3)
    (hq : 0 < q) (G : Finset ℝ) (U : Config n) (V : Frame n) :
    nativeNear a δ κ β q G U V ≤ 160 * outerMark a δ κ β q G U := by
  unfold nativeNear outerMark
  split
  next hu =>
    rw [mul_comm q (rootDensity β U)]
    exact punctured_occupancy _ _ _ hk hk' hq (fine_height_positive U hu)
      (signed_radius U hu hq) _ _ _ _
  next => exact mul_nonneg (by norm_num) (selected_nonneg _ _ _)

/-- All unitary choices are bounded before the link integral. -/
def worstNear (a δ κ β q : ℝ) (G : Finset ℝ) (U : Config n) : ℝ≥0∞ :=
  ⨆ V : Frame n, ENNReal.ofReal (nativeNear a δ κ β q G U V)

theorem worst_bound (a δ β : ℝ) {κ q : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1/3)
    (hq : 0 < q) (G : Finset ℝ) (U : Config n) :
    worstNear a δ κ β q G U ≤ ENNReal.ofReal
      (min (32 * originalStrip a δ κ β q G U) (160 * outerMark a δ κ β q G U)) :=
  iSup_le fun V => ENNReal.ofReal_le_ofReal
    (le_min (nativeNear_bound a δ β hk (by linarith) hq G U V)
      (native_punctured a δ β hk hk' hq G U V))

/-- A lower integral of nonnegative functions supported eventually nowhere
converges to zero under a finite cap. The measurable minorants are chosen
with exactly the same integrals. No eigenvector selection is involved. -/
theorem lower_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : ℕ → Ω → ℝ≥0∞) (C : ℝ) (hc : ∀ k z, f k z ≤ ENNReal.ofReal C)
    (h : ∀ z, ∀ᶠ k in atTop, f k z = 0) :
    Tendsto (fun k => ∫⁻ z, f k z ∂μ) atTop (𝓝 0) := by
  choose g hm hl he using fun k => exists_measurable_le_lintegral_eq μ (f k)
  have hh : ∀ᵐ z ∂μ, Tendsto (fun k => g k z) atTop (𝓝 0) := by
    refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    filter_upwards [h z] with k hk
    exact le_antisymm (zero_le _) ((hl k z).trans_eq hk)
  have ht := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (f := fun _ => 0) (fun _ => ENNReal.ofReal C) hm
    (fun k => Eventually.of_forall fun z => (hl k z).trans (hc k z))
    (lintegral_const_lt_top ENNReal.ofReal_ne_top).ne hh
  simp_rw [he]
  simpa using ht

/-- The physical single-spectrum bound tends to zero at this fixed n, even
when an entire component carries an exact atom at a frozen boundary. -/
theorem native_outer_limit (n : ℕ) [NeZero n] (a δ β q : ℝ) (G : Finset ℝ)
    {κ : ℕ → ℝ} (hk : Tendsto κ atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ U, ENNReal.ofReal (outerMark a δ (κ k) β q G U)
      ∂linkMeasure n) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  refine lower_limit (linkMeasure n) _ (q^2 * bareCap n β) ?_ ?_
  · intro k U
    exact ENNReal.ofReal_le_ofReal ((selected_cap _ _ _).trans (density_sq_cap β q U))
  · intro U
    filter_upwards [fringe_empty hk (grid a δ G) (fineSpectrum U)] with k he
    simp [outerMark, he, selected]

theorem native_near_limit (n : ℕ) [NeZero n] (a δ β : ℝ) {q : ℝ} (hq : 0 < q)
    (G : Finset ℝ) {κ : ℕ → ℝ} (hk : Tendsto κ atTop (𝓝 0))
    (hr : ∀ k, κ k ∈ Set.Icc (0:ℝ) (1/3)) :
    Tendsto (fun k => ∫⁻ U, worstNear a δ (κ k) β q G U ∂linkMeasure n) atTop (𝓝 0) := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  refine lower_limit (linkMeasure n) _ (160 * (q^2 * bareCap n β)) ?_ ?_
  · intro k U
    refine (worst_bound a δ β (hr k).1 (hr k).2 hq G U).trans ?_
    apply ENNReal.ofReal_le_ofReal
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      ((selected_cap _ _ _).trans (density_sq_cap β q U)) (by norm_num))
  · intro U
    filter_upwards [fringe_empty hk (grid a δ G) (fineSpectrum U)] with k he
    have hu := worst_bound a δ β (hr k).1 (hr k).2 hq G U
    apply le_antisymm _ (zero_le _)
    refine hu.trans ((ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ?_)
    simp [outerMark, he, selected]

end
end XuGap.Sprint09

#print axioms XuGap.Sprint09.bump_bounds
#print axioms XuGap.Sprint09.collar_bounds
#print axioms XuGap.Sprint09.plaquette_trace
#print axioms XuGap.Sprint09.weight_bounds
#print axioms XuGap.Sprint09.density_cap
#print axioms XuGap.Sprint09.density_sq_cap
#print axioms XuGap.Sprint09.native_punctured
#print axioms XuGap.Sprint09.worst_bound
#print axioms XuGap.Sprint09.lower_limit
#print axioms XuGap.Sprint09.native_outer_limit
#print axioms XuGap.Sprint09.native_near_limit
