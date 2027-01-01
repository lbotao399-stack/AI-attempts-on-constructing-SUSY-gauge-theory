import ChargeLimit.ProbeVacuum

/-! The integrated cost of the Gaussian assigned to large displacements is bounded by the true vacuum partition. -/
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


def major (R β : ℝ) (Y : Links (Free N)) :=
  Real.exp (-R * (m N:ℝ)) * Real.exp (-((1/1024)*β) * distSq Y 1)

lemma major_pos (R β : ℝ) (Y : Links (Free N)) : 0 < major R β Y :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma major_int (R β : ℝ) (N : ℕ+) : Integrable (major R β) (law (Free N)) := by
  have hh : Continuous (major R β (N:=N)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (Gibbs.dist_cont 1)))
  exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma reduce_gaussian {r : ℝ} (hr : 0 < r)
    (hg : Gibbs.gaussian (1/1024 * β) ≤ C * Gibbs.mass r)
    (hs : R = loss c + K + C) (N : ℕ+) :
    (∫ Y, major R β Y ∂law (Free N)) ≤
      Real.exp (-(loss c + K) * (m N:ℝ)) * Gibbs.mass r ^ m N := by
  unfold major
  rw [integral_const_mul,Gibbs.product]
  have h := hg.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp C)) (Gibbs.mass_pos hr).le)
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Gibbs.gaussian_pos _) h (m N)) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,exp_pow,← mul_assoc,← Real.exp_add,hs]
  congr 2
  ring

theorem major_small (hc : IsCutoff c) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ β in atTop, ∀ N : ℕ+,
      (∫ Y, major R β Y ∂law (Free N)) ≤ partition β c (1:GaugeField N) := by
  obtain ⟨ε,u,K,_,_,hK,h⟩ := Gibbs.uniform hc
  obtain ⟨C,hC,hg⟩ := Gibbs.upper (by norm_num : (0:ℝ) < 1/1024)
  refine ⟨loss c + K + C,hC.trans (le_add_of_nonneg_left (by unfold loss; positivity)),?_⟩
  filter_upwards [h] with β hb
  obtain ⟨r,hr⟩ := hb
  intro N
  exact (reduce_gaussian (c:=c) (K:=K) hr.radius (hg _ _ hr.positive hr.radius hr.scale) rfl N).trans
    (lower hr N)

end ChargeLimit.Laplace.Probe
