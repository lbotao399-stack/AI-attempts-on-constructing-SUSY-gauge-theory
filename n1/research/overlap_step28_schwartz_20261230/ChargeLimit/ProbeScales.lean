import ChargeLimit.ProbeMajor

/-! Constants are chosen before the coupling, period and field. The final derivative scale is linear in the number of free links. -/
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


structure Constants (H : Force.Collar c) where
  G : Guard H
  B : ℝ
  R : ℝ
  b : 1 ≤ B
  near : 6*G.k ≤ B
  far : 6*G.b ≤ B
  energy : ∀ {N : ℕ+} {Y : Links (Free N)} {X : Chart.Field N}, ‖X‖ ≤ 1 →
    Jet (phase Y) X (B * distSq Y 1) 1
  cost : 1 ≤ R
  majorized : ∀ᶠ β in atTop, ∀ N : ℕ+,
    (∫ Y, major R β Y ∂law (Free N)) ≤ partition β c (1:GaugeField N)

lemma constants (H : Force.Collar c) : Nonempty (Constants H) := by
  obtain ⟨G⟩ := guards H
  obtain ⟨B,hB,hp⟩ := phase_control
  obtain ⟨R,hR,hc⟩ := major_small H.valid
  let L := max B (max (6*G.k) (6*G.b))
  refine ⟨⟨G,L,R,hB.trans (le_max_left _ _),(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),?_,hR,hc⟩⟩
  exact fun hx => (hp _ _ hx).mono (mul_le_mul_of_nonneg_right
    (le_max_left _ _) (dist_nonneg _ _)) le_rfl

namespace Constants
variable (J : Constants H)

def limit := 1024 * (J.B + J.R)
def scale := J.B + 1 + J.B * (J.limit + 3072)
def rate (N : ℕ+) := J.scale * (m N:ℝ)

lemma bpos : 0 < J.B := one_pos.trans_le J.b

lemma lim : 2048 ≤ J.limit := by unfold limit; linarith [J.b,J.cost]

lemma scale_ge : 256 * J.B ≤ J.scale := by
  unfold scale
  linarith [mul_le_mul_of_nonneg_left J.lim J.bpos.le,J.b]

lemma rate_ge (N : ℕ+) : J.scale ≤ J.rate N :=
  le_mul_of_one_le_right (by linarith [J.scale_ge,J.b]) (m_one _)

lemma large (N : ℕ+) : 1 ≤ J.rate N :=
  le_trans (by linarith [J.scale_ge,J.b]) (J.rate_ge N)

lemma bound (N : ℕ+) : J.B * (m N:ℝ) ≤ J.rate N :=
  mul_le_mul_of_nonneg_right (by linarith [J.scale_ge,J.b]) (m_pos N).le

lemma le_one (hx : J.rate N * ‖X‖ ≤ 1) : ‖X‖ ≤ 1 :=
  (le_mul_of_one_le_left (norm_nonneg _) (J.large _)).trans hx

end Constants

end ChargeLimit.Laplace.Probe
