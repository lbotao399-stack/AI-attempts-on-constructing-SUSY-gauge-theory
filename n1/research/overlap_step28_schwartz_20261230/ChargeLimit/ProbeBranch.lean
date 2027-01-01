import ChargeLimit.ProbeRay

/-! Realizing every sufficiently short ray on the globally minimizing branch uniformly in the period. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}
open Gibbs (m m_pos distSq dist_nonneg)
variable {H : Force.Collar c}
variable {J : Constants H} {t u : ℝ} {Z : Chart.Field N} {U : GaugeField N}
open Chart (Bounds encode)
open Chart.Bounds.Modulus (budget budget_pos opt_bound)
open Chart.Coordinates (total_small data classical Control)
open ComplexLink (length_nonneg length_sq length_norm length_scale)
open Fluctuation (center rateShift shift)
variable {A : Tree.Links N} {L : Bounds c} {M : ℝ}


theorem curves (L : Bounds c) : ∃ r M, 0 < r ∧ 1 ≤ M ∧ Curves r M := by
  obtain ⟨T⟩ := Chart.Coordinates.control L
  obtain ⟨ε,_,D,hε,_,hD,h⟩ := L.cubic
  obtain ⟨δ,hδ,hh⟩ := total_small T.radius_pos (lt_min L.margin_pos hε)
  let M := max (1+L.K) (max (Real.sqrt (budget L)) D)
  have hK : 1+L.K ≤ M := le_max_left _ _
  have hm : 1 ≤ M := (le_add_of_nonneg_right L.K_pos.le).trans hK
  have hM : Real.sqrt (budget L) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hd : D ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Real.sqrt δ,M,Real.sqrt_pos.mpr hδ,hm,?_⟩
  intro N A t ht
  rw [← length_scale] at ht
  have ht' : Forest.mass (t • A) < δ := by
    rw [← length_sq]
    exact (pow_lt_pow_left₀ ht (length_nonneg _) (by decide : (2:ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt hδ.le)
  obtain ⟨hh1,hdata,hnear⟩ := hh _ ht'
  obtain ⟨hr,hε'⟩ := lt_min_iff.mp hh1
  rw [Gibbs.ray] at hdata hnear
  refine ⟨L.lift 0 (t • A),?_,?_,?_,?_⟩
  · rw [Fluctuation.identify T hnear,Control.point,hdata]
    rfl
  · refine (L.lift_small L.zero_le hr.le).trans ?_
    have hb := mul_le_mul hK (length_norm (t • A)) (norm_nonneg _) (zero_le_one.trans hm)
    rwa [length_scale,mul_left_comm M] at hb
  · exact sq_bound (speed_bound L hM A)
      (mul_nonneg (zero_le_one.trans hm) (length_nonneg _))
  have hu := h 0 (t • A) (by rwa [Bounds.amplitude,abs_zero,zero_add])
  have hv := hu.2.1
  rw [Bounds.amplitude,abs_zero,zero_add] at hv
  have hj := bend L hM hD hd (A:=t • A) hv
  rwa [velocity_scale,length_scale,mul_left_comm M] at hj

end ChargeLimit.Laplace.Probe
