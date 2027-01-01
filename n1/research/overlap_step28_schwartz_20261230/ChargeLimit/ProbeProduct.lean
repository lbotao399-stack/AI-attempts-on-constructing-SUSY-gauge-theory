import ChargeLimit.ProbeCut

/-! Summation of all local cutoff scales by cardinality. -/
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


lemma exp_pow (x : ℝ) (n : ℕ) : (Real.exp x)^n = Real.exp ((n:ℝ) * x) :=
  (Real.exp_nat_mul x n).symm

lemma face_bound {b C : ℝ} (hb : 0 ≤ b) (h : 6 * b ≤ C) (N : ℕ+) :
    ((faces N).card:ℝ) * b ≤ C * (m N:ℝ) := by
  apply (mul_le_mul_of_nonneg_right (FreeHessian.face_count N) hb).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (m_pos _).le

lemma cutoff_nn (H : Force.Collar c) (Y : Links (Free N)) (X : Chart.Field N) :
    0 ≤ cutoff H Y X := by
  refine Finset.prod_nonneg fun p _ => ?_
  rw [cut, trace_actual,← H.eq]
  exact H.valid.nonneg _

lemma Guard.good (G : Guard H) (hC : 6*G.k ≤ C) (hy : distSq Y 1 ≤ G.r)
    (hx : ‖X‖ ≤ 1) (hd : C * (m N:ℝ) * ‖X‖ ≤ 1) :
    Jet (cutoff H Y) X (cutoff H Y 0 * Real.exp 1) (C * (m N:ℝ)) := by
  have hh := face_bound (zero_le_one.trans G.scale) hC N
  refine (Jet.prod (faces N) (fun p hp => G.nearby hp hy hx)).mono ?_ hh
  rw [Finset.prod_mul_distrib,Finset.prod_const,exp_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hh (norm_nonneg X)).trans hd))
    (cutoff_nn H Y 0)

lemma Guard.crude (G : Guard H) (hC : 6 * G.b ≤ C) (Y : Links (Free N))
    (hx : ‖X‖ ≤ 1) :
    Jet (cutoff H Y) X (Real.exp (C * (m N:ℝ))) (C * (m N:ℝ)) := by
  have hh := face_bound (zero_le_one.trans G.large) hC N
  refine (Jet.prod (faces N) (fun p _ => G.all (Y:=Y) p hx)).mono ?_
    ((mul_le_mul_of_nonneg_left G.large (Nat.cast_nonneg _)).trans hh)
  rw [Finset.prod_const]
  apply le_trans (b:=Real.exp G.b ^ (faces N).card)
  · exact pow_le_pow_left₀ (zero_le_one.trans G.large)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  rw [exp_pow]
  exact Real.exp_le_exp.mpr hh

end ChargeLimit.Laplace.Probe
