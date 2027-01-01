import ChargeLimit.HaarProduct

/-! Assemble the differentiability and positivity conditions on the product, keeping the same radius. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

lemma product_ok (h : ∀ᶠ p : Links E × Space E in 𝓝 (x,u), ∀ i, OK (p.1 i,p.2 i)) :
    DifferentiableAt ℝ (shift x) u ∧ ContinuousAt (Function.uncurry shift) (x,u) ∧
    ContinuousAt (Function.uncurry jac) (x,u) ∧ 0 < jac x u := by
  have hp (i : E) : Continuous (fun p : Links E × Space E => (p.1 i,p.2 i)) :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  have hs (i : E) := h.self_of_nhds i
  have hd (i : E) : DifferentiableAt ℝ (offset (x i)) (u i) := (hs i).1
  refine ⟨(links_diff hd).differentiableAt,continuousAt_pi.mpr (fun i => ?_),?_,?_⟩
  · exact (hs i).2.1.comp (f:=fun p : Links E × Space E => (p.1 i,p.2 i)) (x:=(x,u))
      (hp i).continuousAt
  · have he (i : E) : ContinuousAt (fun p : Links E × Space E => value (p.1 i) (p.2 i)) (x,u) :=
      (hs i).2.2.1.comp (f:=fun p : Links E × Space E => (p.1 i,p.2 i)) (x:=(x,u))
        (hp i).continuousAt
    change Tendsto _ _ (𝓝 (jac x u))
    rw [jac_links hd]
    apply (tendsto_finsetProd Finset.univ (fun i _ => (he i).tendsto)).congr'
    exact h.mono fun p hp => (jac_links (x:=p.1) (u:=p.2) (fun i => (hp i).1)).symm
  rw [jac_links hd]
  exact Finset.prod_pos fun i _ => (hs i).2.2.2.1

end ChargeLimit.LocalHaar
