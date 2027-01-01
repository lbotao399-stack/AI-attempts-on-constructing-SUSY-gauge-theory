import ChargeLimit.HaarShift

/-! The inverse transport has a continuous Jacobian near the base pair and determinant one at that pair. -/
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

lemma derivative {p : Env E × Space E}
    (h : ContDiffAt ℝ 2 (Function.uncurry extend) p) :
    ContinuousAt (fun z : Env E × Space E => fderiv ℝ (extend z.1) z.2) p := by
  let f := fun z : Env E × Space E => extend z.1
  have hf : ContDiffAt ℝ 2 (Function.uncurry f) (p,p.2) :=
    h.comp (f:=fun z : (Env E × Space E) × Space E => (z.1.1,z.2)) (p,p.2)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact (hf.fderiv (g:=Prod.snd) (m:=1) contDiffAt_snd (by norm_num)).continuousAt

lemma jac_one (E : Type) [Fintype E] : jac (1:Links E) 0 = 1 := by
  have he : shift (1:Links E) =ᶠ[𝓝 0] id := by
    filter_upwards [left E] with u hu
    simp only [shift,inv_one,one_mul,hu,id]
  rw [jac,he.fderiv_eq,fderiv_id]
  simp [ContinuousLinearMap.det]

lemma good (E : Type) [Fintype E] :
    ∀ᶠ z : Links E × Space E in 𝓝 (1,0),
      DifferentiableAt ℝ (shift z.1) z.2 ∧
      ContinuousAt (Function.uncurry shift) z ∧ ContinuousAt (Function.uncurry jac) z := by
  have ht := (transform E).tendsto (1,0)
  have hs : ContDiffAt ℝ 2 (Function.uncurry extend) (entry (1:Links E)⁻¹,(0:Space E)) := by
    rw [inv_one]
    exact (smooth E).of_le (by simp)
  filter_upwards [ht.eventually (hs.eventually (by norm_num))] with z hz
  have h : ContDiffAt ℝ 2 (Function.uncurry extend) (entry z.1⁻¹,z.2) := hz
  refine ⟨?_,h.continuousAt.comp (f:=fun p : Links E × Space E => (entry p.1⁻¹,p.2)) (x:=z) (transform E).continuousAt,?_⟩
  · exact (h.differentiableAt (by norm_num)).comp z.2
      (f:=fun u : Space E => (entry z.1⁻¹,u))
      (by fun_prop)
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp
    ((derivative h).comp (f:=fun p : Links E × Space E => (entry p.1⁻¹,p.2)) (x:=z) (transform E).continuousAt)).abs

end ChargeLimit.LocalHaar
