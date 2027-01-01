import ChargeLimit.ProbeProduct

/-! A uniform vacuum lower bound from the genuine small-ball estimate, including the Wilson constant. -/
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


lemma offset_unit (p : Face N) : stamp p 1 = 0 := by
  funext i
  rw [stamp,Laplace.unit,Pi.one_apply,offset_one]
  rfl

lemma prefactor_unit (hc : IsCutoff c) (N : ℕ+) :
    prefactor c (1:GaugeField N) 1 = c 1 ^ (faces N).card := by
  obtain ⟨H⟩ := Force.collar hc
  have he := actual_cut H 1 (0:Chart.Field N)
  rw [Chart.field_zero,one_mul] at he
  rw [prefactor,← he,cutoff]
  simp only [offset_unit,map_zero,show ((0:Box),(0:Panel)) = 0 from rfl,at_identity,
    Finset.prod_const]

def loss (c : SU2 → ℝ) := 6 * |Real.log (c 1)|

lemma prefactor_floor (hc : IsCutoff c) (N : ℕ+) :
    Real.exp (-(loss c) * (m N:ℝ)) ≤ prefactor c (1:GaugeField N) 1 := by
  rw [← Real.le_log_iff_exp_le (pre_pos hc N),prefactor_unit hc,Real.log_pow,neg_mul]
  have h := face_bound (abs_nonneg (Real.log (c 1))) (C:=loss c) le_rfl N
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (c 1)))
    (Nat.cast_nonneg (α:=ℝ) (faces N).card)
  linarith

lemma lower {ε u : ℝ} {hc : IsCutoff c} (h : Gibbs.Common β ε u K r hc) (N : ℕ+) :
    Real.exp (-(loss c + K) * (m N:ℝ)) * Gibbs.mass r ^ m N ≤
      partition β c (1:GaugeField N) := by
  obtain ⟨G,hG⟩ := h.unit N
  have he := Laplace.pointwise β hc (1:GaugeField N) 1
  rw [unit,integrand,cold,mul_zero,Real.exp_zero,mul_one] at he
  have hd := hG.lower
  rw [Gibbs.base,h.peak_unit,he,exact_density β hc,mul_assoc,mul_assoc] at hd
  have hh := (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp hd
  refine le_trans ?_ hh
  rw [neg_add,add_mul,Real.exp_add,mul_right_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_right (prefactor_floor hc N)
    (mul_nonneg (pow_nonneg (Gibbs.mass_pos h.radius).le _) (Real.exp_pos _).le)

end ChargeLimit.Laplace.Probe
