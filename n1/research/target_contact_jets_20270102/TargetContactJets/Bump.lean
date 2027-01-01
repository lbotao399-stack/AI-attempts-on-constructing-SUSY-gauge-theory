import TargetContactJets.Coefficients

/-! A normalized compact smooth test recovers the value of a continuous residual in the momentum plane. This includes the plane of dimension zero. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
def bump (p : Chart m) (n : ℕ) : ContDiffBump p :=
  ⟨1 / (n+1 : ℝ) / 2,1 / (n+1 : ℝ),by positivity,by
    have a : 0 < 1 / (n+1 : ℝ) := by positivity
    linarith⟩

def approx (p : Chart m) (n : ℕ) :=
  (bump p n).normed volume

theorem approx_bound (p : Chart m) (n : ℕ) (f : Chart m → ℂ)
    (h : Continuous f) {ε : ℝ} (e : ∀ q, dist q p < (bump p n).rOut → ‖f p - f q‖ ≤ ε)
    (s : (∫ q, approx p n q • f q) = 0) : ‖f p‖ ≤ ε := by
  have c : Continuous (approx p n) :=
    ((bump p n).contDiff_normed (n:=⊤)).continuous
  have k : HasCompactSupport (approx p n) := (bump p n).hasCompactSupport_normed
  have a : ∀ g : Chart m → ℂ, Continuous g → Integrable (fun q => approx p n q • g q) := by
    intro g hg
    exact (c.smul hg).integrable_of_hasCompactSupport k.smul_right
  have r : (∫ q, approx p n q • (f p - f q)) = f p := by
    simp only [smul_sub]
    rw [integral_sub (a _ continuous_const) (a _ h),s,sub_zero]
    exact (bump p n).integral_normed_smul volume _
  have v : Integrable (fun q => approx p n q • ε) :=
    (c.smul continuous_const).integrable_of_hasCompactSupport k.smul_right
  calc
    ‖f p‖ = ‖∫ q, approx p n q • (f p - f q)‖ := by rw [r]
    _ ≤ ∫ q, approx p n q • ε := by
      apply norm_integral_le_of_norm_le v
      filter_upwards with q
      by_cases z : approx p n q = 0
      · simp [z]
      have w : q ∈ Function.support ((bump p n).normed volume) := z
      rw [ContDiffBump.support_normed_eq,Metric.mem_ball] at w
      have t : 0 ≤ approx p n q := (bump p n).nonneg_normed _
      rw [norm_smul,Real.norm_of_nonneg t,smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (e _ w) t
    _ = ε := (bump p n).integral_normed_smul volume _

end
end TargetContactJets

#print axioms TargetContactJets.bump
#print axioms TargetContactJets.approx
#print axioms TargetContactJets.approx_bound
