import ChargeLimit.GMIntegral

/-! Uniform bounds on a fixed finite family of inner cells, including the periodic zero mode. No external shift is Taylor-expanded there. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
open FiniteScreen (center period_pos real_top mesh_limit eventually_four)
variable {m R : ℝ}

lemma finite_bound (hm : 0 < m) (i j : Fin 4) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ+ in atTop, ∀ x : Space, ‖x‖ ≤ R →
      |value i j m (mesh N) (sample x)| ≤ B := by
  obtain ⟨P,n,hR⟩ := (eventually_four.and (real_top.eventually (eventually_ge_atTop (4*R)))).exists
  change 4*R ≤ (P.val:ℝ) at hR
  let f (k : Lattice P) := |value i j m 0 (index k - corner)| + 1
  have hf (k : Lattice P) : 0 ≤ f k := by unfold f; positivity
  have hh (k : Lattice P) : ∀ᶠ N in atTop,
      |value i j m (mesh N) (index k - corner)| ≤ f k :=
    (((value_cont hm.ne' i j (index k - corner)).tendsto.comp mesh_limit).abs).eventually
      (ge_mem_nhds (lt_add_one _))
  refine ⟨∑ k, f k,Finset.sum_nonneg (fun k _ => hf k),?_⟩
  filter_upwards [eventually_all.mpr hh] with N hn
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (Annulus.covered (x:=x) n (by linarith))
  rw [sample,FiniteScreen.center_eq hk]
  exact (hn k).trans (Finset.single_le_sum (fun a _ => hf a) (Finset.mem_univ k))

lemma inner_coeff (hm : 0 < m) (i j : Fin 4) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ+ in atTop, ∀ x : Space, ‖x‖ ≤ R →
      |coefficient i j (mesh N) m x| ≤ B := by
  let F : ℝ × Space → ℝ := fun z => coefficient i j z.1 m z.2
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun _ =>
    (coefficient_s i j contDiffAt_fst (contDiffAt_const (c:=m)) contDiffAt_snd
      (Or.inl hm.ne')).continuousAt
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_closedBall (0:Space) R))
    |>.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  filter_upwards [mesh_limit.eventually (ge_mem_nhds zero_lt_one)] with N hN
  intro x hx
  rw [← Real.norm_eq_abs]
  exact (hC (mesh N,x) ⟨⟨(mesh_pos N).le,hN⟩,mem_closedBall_zero_iff.mpr hx⟩).trans (le_max_left _ _)

end ChargeLimit.VectorLoop.MeshLimit
