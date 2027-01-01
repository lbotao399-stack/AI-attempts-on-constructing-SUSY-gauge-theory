import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Semantic extraction only. Exact Space/Test from Paper.Target /
TargetReconstruction.Statements, size/shift from exact #2330
Periodic.Nodes blob091159588... and size_nonneg from ChainGeometry.
The two proof bodies are copied from the actual broad source.
This is not an exact #2330 transitive dependency replay. -/
namespace ActualCompactTestValidation
open Metric Complex
open scoped ContDiff SchwartzMap BigOperators
noncomputable section
abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev Test := 𝓢(Space, ℂ)
def shift (a : Space) (f : Test) : Test := SchwartzMap.compSubConstCLM ℂ a f
def size (r : ℕ) (f : Test) : ℝ := (Finset.range (r+1)).sup (SchwartzMap.seminorm ℂ 0) f
theorem size_nonneg (r : ℕ) (f : Test) : 0 ≤ size r f := apply_nonneg _ _

theorem size_shift_sub (r : ℕ) (a : Space) (f : Test) :
    size r (shift a f-f) ≤ ‖a‖*size (r+1) f := by
  refine Seminorm.finset_sup_apply_le (mul_nonneg (norm_nonneg _) (size_nonneg _ _)) fun n hn=>?_
  have hn' : n+1∈Finset.range (r+2) := by
    have h := Finset.mem_range.mp hn
    exact Finset.mem_range.mpr (by omega)
  have hd : Differentiable ℝ (iteratedFDeriv ℝ n (⇑f)) :=
    ContDiff.differentiable_iteratedFDeriv (m:=n) (n:=((n+1:ℕ):ℕ∞))
      (by exact_mod_cast Nat.lt_succ_self n) (f.smooth _)
  have hbound (x : Space) :
      ‖fderiv ℝ (iteratedFDeriv ℝ n (⇑f)) x‖≤size (r+1) f := by
    rw [norm_fderiv_iteratedFDeriv]
    have hb : ‖iteratedFDeriv ℝ (n+1) (⇑f) x‖≤SchwartzMap.seminorm ℂ 0 (n+1) f := by
      simpa using SchwartzMap.le_seminorm ℂ 0 (n+1) f x
    exact hb.trans (Seminorm.le_finset_sup_apply hn')
  refine SchwartzMap.seminorm_le_bound ℂ 0 n _ (mul_nonneg (norm_nonneg _) (size_nonneg _ _)) fun x=>?_
  have h := (convex_univ : Convex ℝ (Set.univ:Set Space)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>(hd z)) (fun z _=>hbound z) (Set.mem_univ x) (Set.mem_univ (x-a))
  change ‖x‖^0*‖iteratedFDeriv ℝ n (⇑(shift a f-f)) x‖≤_
  rw [pow_zero,one_mul]
  change ‖iteratedFDeriv ℝ n ((⇑(shift a f))-(⇑f)) x‖≤_
  rw [iteratedFDeriv_sub_apply ((shift a f).smooth _).contDiffAt (f.smooth _).contDiffAt]
  change ‖iteratedFDeriv ℝ n (fun z=>f (z-a)) x-iteratedFDeriv ℝ n (⇑f) x‖≤_
  rw [iteratedFDeriv_comp_sub]
  have he : (x-a)-x=-a := by abel
  rw [he,norm_neg,mul_comm] at h
  exact h


theorem witnessBall {g : Test} {c y : Space} {a ρ : ℝ}
    (ha : 0<a) (haρ : a≤ρ/16)
    (h : ∀ x∈tsupport g,∀ μ,|x μ-c μ|≤a)
    (hy : y∈tsupport g) :
    tsupport g⊆closedBall y (ρ/4) := by
  intro x hx
  rw [mem_closedBall,dist_eq_norm]
  have hρ : 0<ρ := by linarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0≤ρ/4)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord (μ : Fin 4) : |(x-y) μ|≤2*a := by
    rw [PiLp.sub_apply]
    have hp := abs_sub_le (x μ) (c μ) (y μ)
    rw [abs_sub_comm (c μ) (y μ)] at hp
    linarith [h x hx μ,h y hy μ]
  calc
    ∑ μ : Fin 4,((x-y) μ)^2 ≤ ∑ μ : Fin 4,(2*a)^2 := by
      apply Finset.sum_le_sum
      intro μ _
      have hq := (sq_le_sq₀ (abs_nonneg ((x-y) μ)) (by positivity : 0≤2*a)).mpr (hcoord μ)
      simpa [sq_abs] using hq
    _ =16*a^2 := by norm_num [Fin.sum_univ_four] <;> ring
    _ ≤ (ρ/4)^2 := by nlinarith


end
end ActualCompactTestValidation
#print axioms ActualCompactTestValidation.size_shift_sub
#print axioms ActualCompactTestValidation.witnessBall
