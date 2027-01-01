import ChargeLimit.DirectScale
import ChargeLimit.DirectPair

/-! The multiplicative classical correction is uniformly near one and depends only on the period, axes and amplitude. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}
open HardStep (measuredGauge measuredSigned paired mode schurCost coefficient)
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ}
open Saddle.Matching (wilsonAt signedAt)
variable {r δ K D U V R a κ : ℝ}
variable {M E F : ℝ} {s : Bool}
variable {p : Channel}

def classicalRatio (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  classicalPair i j N t / schurCost i j N

lemma relative_classical (n₀ : 4 ≤ N.val) (e : i ≠ j)
    (h : |(classicalPair i j N t - schurCost i j N) / wilsonCost N| ≤ M * (|t| * N.val)^2) :
    |classicalRatio i j N t - 1| ≤ M * (1 + AxialSchur.errorScale) * (|t| * N.val)^2 := by
  obtain ⟨he,hp,hl⟩ := AxialSchur.correction (N:=N) (by omega) e
  have hn : (1:ℝ) ≤ N.val := by exact_mod_cast N.pos
  have hv := hl.trans (div_le_self AxialSchur.scale_pos.le (one_le_pow₀ hn))
  have hw := (Screening.cost_pos (N:=N) (by omega)).ne'
  have hs := (AxialSchur.strict (N:=N) (by omega) e).1.ne'
  rw [classicalRatio,div_sub_one hs,← div_mul_div_cancel₀ hw,he,abs_mul,
    abs_of_pos (add_pos one_pos hp),mul_right_comm M]
  exact mul_le_mul h (add_le_add le_rfl hv) (add_pos one_pos hp).le ((abs_nonneg _).trans h)

theorem classical_ratio (L : Chart.Bounds c) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ {N : ℕ+} {t : ℝ}, 4 ≤ N.val →
    |t| * (N.val:ℝ)^2 ≤ δ → ∀ i j, i ≠ j →
      |classicalRatio i j N t - 1| ≤ M * (|t| * N.val)^2 := by
  obtain ⟨δ,M,hd,hM,h⟩ := classical_pair L
  refine ⟨δ,M*(1+AxialSchur.errorScale),hd,mul_pos hM (add_pos one_pos AxialSchur.scale_pos),?_⟩
  intro N t n₀ ht i j e
  exact relative_classical n₀ e (h n₀ ht i j)

end ChargeLimit.BoxLaw
