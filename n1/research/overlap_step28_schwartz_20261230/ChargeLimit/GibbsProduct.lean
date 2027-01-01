import ChargeLimit.GibbsOne

/-! The anchored fiber distance separates exactly and its exponential integral factors into identical single-link Gaussians. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

def distSq (F G : Links E) := ∑ e, ‖(F e).val - (G e).val‖^2

lemma dist_cont (G : Links E) : Continuous (fun F => distSq F G) := by
  apply continuous_finsetSum
  intro e _
  exact ((continuous_subtype_val.comp (continuous_apply e)).sub continuous_const).norm.pow _

lemma dist_nonneg (F G : Links E) : 0 ≤ distSq F G :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma product (s : ℝ) (G : Links E) :
    (∫ F, Real.exp (-s * distSq F G) ∂law E) = gaussian s ^ Fintype.card E := by
  let f (e : E) (g : SU2) := Real.exp (-s * ‖g.val - (G e).val‖^2)
  have he (F : Links E) : Real.exp (-s * distSq F G) = ∏ e, f e (F e) := by
    rw [distSq,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  rw [law,integral_fintype_prod_eq_prod (E:=fun _ : E => SU2) f]
  simp only [f,centered,Finset.prod_const,Finset.card_univ]

lemma cells (U V : GaugeField N) : distance U V = distSq U V := by
  rw [Chart.Coordinates.distance,distSq,Fintype.sum_prod_type,Finset.sum_comm]

lemma exact_distance (V : GaugeField N) (F G : Links (Free N)) :
    distance (fill V F) (fill V G) = distSq F G := by
  rw [cells,distSq,distSq]
  have he (e : Edge (N*2)) (_ : e ∈ Finset.univ)
      (hn : e ∉ Finset.univ.image (TreeHaar.slot N)) :
      ‖(fill V F e).val - (fill V G e).val‖^2 = 0 := by
    rcases TreeHaar.cases_edge e with ⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
    · simp [TreeHaar.branch_fill]
    · simp [TreeHaar.last]
    exact (hn (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩)).elim
  rw [← Finset.sum_subset (Finset.subset_univ _) he,
    Finset.sum_image (TreeHaar.slot N).injective.injOn]
  exact Finset.sum_congr rfl fun e _ => by rw [TreeHaar.free,TreeHaar.free]

end ChargeLimit.Gibbs
