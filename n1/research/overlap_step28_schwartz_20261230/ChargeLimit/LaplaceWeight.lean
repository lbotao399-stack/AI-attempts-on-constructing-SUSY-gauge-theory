import ChargeLimit.LaplaceHeat

/-! Remove the known exponential constant everywhere, with the same cutoff and all fine plaquettes. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

def prefactor (c : SU2 → ℝ) (V : GaugeField N) (F : Links (Free N)) :=
  wilsonWeight 0 c (fill V F)

def integrand (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) (F : Links (Free N)) :=
  prefactor c V F * Real.exp (-β * action V F)

def partition (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  ∫ F, integrand β c V F ∂law (Free N)

lemma pre_cont (hc : IsCutoff c) (V : GaugeField N) : Continuous (prefactor c V) :=
  TreeHaar.cont 0 hc V

lemma pre_nn (hc : IsCutoff c) (V : GaugeField N) (F : Links (Free N)) :
    0 ≤ prefactor c V F :=
  (wilsonFamily N 0 hc).nonneg _

lemma pre_pos (hc : IsCutoff c) (N : ℕ+) :
    0 < prefactor c (1 : GaugeField N) 1 := by
  rw [prefactor,unit]
  exact Optimum.cold_positive hc _ _

lemma int_cont (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    Continuous (integrand β c V) :=
  (pre_cont hc V).mul (continuous_const.mul (action_cont V)).rexp

lemma int_nn (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) (F : Links (Free N)) :
    0 ≤ integrand β c V F :=
  mul_nonneg (pre_nn hc V F) (Real.exp_pos _).le

lemma int_ok (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    Integrable (integrand β c V) (law (Free N)) :=
  (int_cont β hc V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma weight_eq (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    wilsonWeight β c U = Real.exp (β * ((Force.faces N).card - Force.action U)) *
      ∏ p ∈ Force.faces N, c (Force.loop p U) := by
  exact (Force.majorant hc (β:ℂ) U).symm.trans (Force.density_norm hc (β:ℂ) U)

lemma pointwise (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) (F : Links (Free N)) :
    wilsonWeight β c (fill V F) =
      Real.exp (β * (Force.faces N).card) * integrand β c V F := by
  rw [weight_eq β hc,integrand,prefactor,weight_eq 0 hc,zero_mul,Real.exp_zero,one_mul,
    action,mul_comm (∏ p ∈ Force.faces N, c _),← mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem exact_density (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    TreeHaar.density β c V = Real.exp (β * (Force.faces N).card) * partition β c V := by
  simp only [TreeHaar.density,pointwise β hc,integral_const_mul,partition]

theorem positive (β : ℝ) (hc : IsCutoff c) (N : ℕ+) :
    0 < partition β c (1 : GaugeField N) := by
  have h := (TreeHaar.exists_positive β hc (1 : GaugeField N)).mpr
    ⟨1,Optimum.trivial N,Optimum.cold_positive hc _ _⟩
  rw [exact_density β hc] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

end ChargeLimit.Laplace
