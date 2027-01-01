import ChargeLimit.JointParam

/-! The actual conditional density has a quantitative Schur expansion uniform in the period on a small total-mass domain. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart.Coordinates (total_small)
open Chart.Bounds (amplitude zero_action)

theorem schur_estimate (hc : IsCutoff c) :
    ∃ δ C K : ℝ, 0 < δ ∧ 0 < C ∧ 0 < K ∧
    ∀ᶠ β in atTop, ∀ {N : ℕ+} (A : Tree.Links N), Forest.mass A < δ →
    0 < TreeHaar.density β c (Tree.lift A 1) ∧
    |Laplace.rate β c (Tree.lift A 1) - Tree.effective A/4| ≤
      K * (m N:ℝ) / β + C * ‖A‖ * Forest.mass A := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  obtain ⟨r,C,D,hr,hC,_,h⟩ := L.cubic
  obtain ⟨ε,K,he,hK,hu⟩ := classical_bound hc
  obtain ⟨δ,hd,hs⟩ := total_small (lt_min he T.radius_pos) hr
  refine ⟨δ,C,K,hd,hC,hK,?_⟩
  filter_upwards [hu] with β hβ
  intro N A hA
  obtain ⟨ha,hv,hx⟩ := hs A hA
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hx
  obtain ⟨hp,hp'⟩ := hβ _ h1
  have hj := (h 0 A (by simpa [amplitude] using ha)).1
  rw [amplitude,abs_zero,zero_add,zero_action,sub_zero] at hj
  rw [T.profile_zero h2,hv] at hp'
  exact ⟨hp,(abs_sub_le _ (L.reduced 0 A) _).trans (add_le_add hp' hj)⟩

lemma effective_smul (A : Tree.Links N) (t : ℝ) :
    Tree.effective (t • A) = t^2 * Tree.effective A := by
  simp only [Tree.effective,Whitney.schur,Pi.smul_apply,map_smul,Whitney.action,
    Whitney.mass,smul_eq_mul,mul_pow,Finset.mul_sum]

lemma ray (A : Tree.Links N) (t : ℝ) : Tree.lift (t • A) 1 = Tree.lift A t := by
  funext e
  exact Chart.scaled (Chart.Coordinates.vector A e) t

end ChargeLimit.Gibbs
