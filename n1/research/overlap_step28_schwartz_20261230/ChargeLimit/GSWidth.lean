import ChargeLimit.GSWindow

/-! Choose period-dependent positive widths for arbitrary tolerances, simultaneously over all twelve transverse directions. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Secant

open Matrix
open Screening (Sites mesh mesh_pos)
open RealWave (R W G Q energy link corners waves)
variable {N : ℕ+} {i j a b k l : Fin 4} {c : Root}
  {x y : Lattice N} {h t m : ℝ} {f : Sites N} {s : Bool}
open Fluctuation (pf)
open HardStep (mode)
open BoxLaw (matterRatio)
open Thermal.Vacuum (logPf curvature secant)
variable {w : SU2 → ℝ}
variable {ε : ℕ+ → ℝ} {δ : ℕ+ → ℝ} {α : Type} {L : Filter α}
  {P S : α → ℕ+} {τ σ : α → ℝ} {a₀ : ℝ}

structure Window (m : ℝ) (ε δ : ℕ+ → ℝ) : Prop where
  pos : ∀ N, 0 < δ N
  small : ∀ N, δ N ≤ ((N.val:ℝ)^4)⁻¹
  accurate : ∀ N, 1 < N.val → ∀ t : ℝ, 0 < |t| → |t| ≤ δ N → Within N m (ε N) t

theorem width (hm : 0 < m) (he : ∀ N, 0 < ε N) : ∃ δ, Window m ε δ := by
  have ha (N : ℕ+) :
      ∃ d : ℝ, 0 < d ∧ d ≤ ((N.val:ℝ)^4)⁻¹ ∧
        (1 < N.val → ∀ t : ℝ, 0 < |t| → |t| ≤ d → Within N m (ε N) t) := by
    have hp := FiniteScreen.period_pos N
    by_cases n : 1 < N.val
    · have ht := eventually_nhdsWithin_iff.mp (near_all n hm (he N))
      obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp ht
      refine ⟨min (r/2) ((N.val:ℝ)^4)⁻¹,by positivity,min_le_right _ _,?_⟩
      intro _ t hz hw
      have hx : t ∈ ball (0:ℝ) r := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero]
        exact (hw.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
      exact hh hx (abs_pos.mp hz)
    exact ⟨_,by positivity,le_rfl,fun hn => (n hn).elim⟩
  choose δ hp hl hh using ha
  exact ⟨δ,hp,hl,hh⟩

def Inside (δ : ℕ+ → ℝ) (P : α → ℕ+) (τ : α → ℝ) (L : Filter α) :=
  ∀ᶠ x in L, 0 < |τ x| ∧ |τ x| ≤ δ (P x)

lemma Window.eventual (hw : Window m ε δ) (e : i ≠ j)
    (hn : Tendsto (fun x => (P x).val) L atTop) (ht : Inside δ P τ L) :
    ∀ᶠ x in L, Regular (P x) i j m (τ x) ∧
      |gauge (P x) i j m (τ x) - Holonomy.gauge (P x) i j m| < ε (P x) ∧
      |joint (P x) i j m (τ x) - Holonomy.combined (P x) i j m| < ε (P x) := by
  filter_upwards [ht,hn.eventually (eventually_gt_atTop 1)] with x hx hy
  exact hw.accurate (P x) hy _ hx.1 hx.2 i j e

end ChargeLimit.VectorLoop.Secant
