import ChargeLimit.LaplaceDyadic

/-! Upgrade a local estimate at the unique rooted zero to a global estimate with one higher power of the action. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

variable {f g : Links (Free N) → ℝ} {k : ℕ}

theorem isolated {F : Links (Free N)} (h : action 1 F = 0) : F = 1 := by
  have he : fill 1 F = 1 := Forest.isolated (TreeHaar.fixed _ _) (TreeHaar.product _ _)
    (by rw [Tree.wilson,show Force.action (fill 1 F) = 0 from h,mul_zero])
  rw [← TreeHaar.read_fill 1 F,he,← unit N,TreeHaar.read_fill]

def Vanishes (k : ℕ) (f : Links (Free N) → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ F in 𝓝 (1:Links (Free N)), |f F| ≤ ε * action 1 F ^ k

lemma vanishes_zero (hf : Continuous f) (h : f 1 = 0) : Vanishes 0 f := by
  intro ε hε
  have hu : |f 1| < ε := by rwa [h,abs_zero]
  filter_upwards [hf.abs.continuousAt.eventually (gt_mem_nhds hu)] with F hF
  rw [pow_zero,mul_one]
  exact hF.le

theorem global_bound (hf : Continuous f) (hk : Vanishes k f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F, |f F| ≤ ε * action 1 F ^ k + M * action 1 F ^ (k+1) := by
  obtain ⟨S,hs,ho,h1⟩ := _root_.mem_nhds_iff.mp (hk ε hε)
  have hp (F : Links (Free N)) (h : F ∈ Sᶜ) : 0 < action 1 F := by
    refine (nonneg _ _).lt_of_ne fun he => ?_
    exact h ((isolated he.symm).symm ▸ h1)
  have ht : ContinuousOn (fun F => f F / action 1 F ^ (k+1)) Sᶜ :=
    hf.continuousOn.div ((action_cont _).pow _).continuousOn fun F hF => (pow_pos (hp F hF) _).ne'
  obtain ⟨M,hM⟩ := ho.isClosed_compl.isCompact.exists_bound_of_continuousOn ht
  refine ⟨|M|,abs_nonneg _,fun F => ?_⟩
  have hn := nonneg (1 : GaugeField N) F
  by_cases hF : F ∈ S
  · refine le_trans (hs hF) (le_add_of_nonneg_right (by positivity))
  have he := (hM F hF).trans (le_abs_self M)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos (hp F hF) _),
    div_le_iff₀ (pow_pos (hp F hF) _)] at he
  exact he.trans (le_add_of_nonneg_left (by positivity))

end ChargeLimit.Laplace
