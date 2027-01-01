import ChargeLimit.IRDirection
import ChargeLimit.IRAdmissible
import ChargeLimit.IRCoefficient

/-! Uniform Lipschitz control of the second external momentum derivative. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}

lemma base_deriv (hu : ‖u‖ = 1) (i j : Fin 4) :
    dir (dir (model i j)) (0,u,0) = 2 * coefficient i j u := by
  have he := twice (p:=(0,u,0)) (t:=0) (F:=model i j) (regular i (base j hu))
  change deriv (deriv (curve i j 0 u)) 0 = dir (dir (model i j)) (0,u,0) at he
  have hh := quadratic hu i j
  rw [Screening.quad,smul_eq_mul,he] at hh
  linarith

lemma compact_lip (i j : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ p ∈ zone j, ∀ q ∈ zone j,
      |dir (dir (model i j)) p - dir (dir (model i j)) q| ≤ C * ‖p-q‖ := by
  have hh : LocallyLipschitzOn (zone j) (dir (dir (model i j))) := by
    intro x hx
    have h := (dir_smooth (dir_smooth (regular i hx))).of_le
      (WithTop.coe_le_coe.mpr (le_top (a:=(1:ENat))))
    obtain ⟨K,T,hT,hK⟩ := h.exists_lipschitzOnWith
    exact ⟨K,T,mem_nhdsWithin_of_mem_nhds hT,hK⟩
  obtain ⟨K,hK⟩ := hh.exists_lipschitzOnWith_of_compact (compact _)
  refine ⟨K,K.coe_nonneg,fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm,Real.norm_eq_abs] using hK.dist_le_mul x hx y hy

lemma distance {x : ℝ} (hr : 0 ≤ r) (hs : |s| ≤ x) (u : Space) :
    ‖((r,u,s):Data) - (0,u,0)‖ ≤ r + x := by
  simp only [Prod.norm_def,Prod.mk_sub_mk,sub_self,sub_zero,norm_zero,Real.norm_eq_abs,
    abs_of_nonneg hr]
  have hx := (abs_nonneg _).trans hs
  rw [max_le_iff,max_le_iff]
  exact ⟨by linarith,by constructor <;> linarith⟩

end ChargeLimit.Infrared
