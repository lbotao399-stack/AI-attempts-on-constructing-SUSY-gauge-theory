import ChargeLimit.FiniteLimit

/-! The paired classical minimum at nonzero amplitude with a uniform quartic error before division. -/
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

def classicalPair (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  if t = 0 then schurCost i j N else
    (Optimum.minimum (Tree.lift (mode i j false N) t) +
      Optimum.minimum (Tree.lift (mode i j true N) t)) / (4*t^2)

lemma classical_ray (L : Chart.Bounds c) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧
    ∀ {N : ℕ+} {A : Tree.Links N} {t : ℝ}, SmallProbe A → |t| * (N.val:ℝ)^2 ≤ δ →
      |Optimum.minimum (Tree.lift A t) - t^2 * Tree.effective A / 4| ≤
        M * t^4 * Forest.mass A := by
  obtain ⟨a,M,ha,hM,h⟩ := minimum_quartic L
  refine ⟨Real.sqrt a / 2,M,half_pos (Real.sqrt_pos.mpr ha),hM,?_⟩
  intro N A t hu ht
  rw [← Gibbs.ray,← Gibbs.effective_smul]
  have he := h (hu.color.scale t) (on_ball hu.mass ha ht)
  rw [Chart.Coordinates.total_smul] at he
  refine he.trans ?_
  have hn := pow_le_pow_left₀ (norm_nonneg _) (link_unit hu.unit t) 2
  rw [sq_abs] at hn
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hM.le)
    (mul_nonneg (sq_nonneg _) (Chart.Coordinates.total_nonneg A))).trans_eq (by ring)

lemma sum_classical {x y u v b d : ℝ}
    (h : |x - t^2*u/4| ≤ M*t^4*b) (g : |y - t^2*v/4| ≤ M*t^4*d) (ht : t ≠ 0) :
    |(x+y)/(4*t^2) - (u+v)/16| ≤ (M/4) * t^2 * (b+d) := by
  have hp : 0 < 4*t^2 := by positivity
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp,
    show x+y-4*t^2*((u+v)/16) = (x-t^2*u/4)+(y-t^2*v/4) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h g).trans_eq (by ring))

end ChargeLimit.BoxLaw
