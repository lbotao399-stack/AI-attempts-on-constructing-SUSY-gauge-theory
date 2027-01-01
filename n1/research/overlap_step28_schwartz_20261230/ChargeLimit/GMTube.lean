import ChargeLimit.GMStrip

/-! A common interval for external shifts on the entire compact radial strip, including the massless boundary. -/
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

def tube (δ : ℝ) := strip ×ˢ Icc (-δ) δ

lemma neighborhood (i j : Fin 4) : ∃ δ : ℝ, 0 < δ ∧
    ∀ p ∈ tube δ, ContDiffAt ℝ 3 (model i j) p := by
  let S := {p : Data | ContDiffAt ℝ 3 (model i j) p}
  have ht : strip ×ˢ ({0}:Set ℝ) ⊆ interior S := by
    rintro ⟨⟨r,h,u⟩,s⟩ ⟨hp,hs⟩
    have hz : s = 0 := hs
    subst s
    have hh := (model_smooth i j (strip_safe hp)).of_le
      (WithTop.coe_le_coe.mpr (le_top (a:=(3:ENat))))
    exact mem_interior_iff_mem_nhds.mpr (hh.eventually (by norm_num))
  obtain ⟨U,V,_,hv,hu,h₀,he⟩ :=
    generalized_tube_lemma strip_compact isCompact_singleton isOpen_interior ht
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp
    (hv.mem_nhds (h₀ (mem_singleton (0:ℝ))))
  refine ⟨δ/2,half_pos hd,?_⟩
  intro x hx
  apply interior_subset (he ⟨hu hx.1,hs ?_⟩)
  rw [Metric.mem_ball,Real.dist_eq,sub_zero]
  exact (abs_le.mpr hx.2).trans_lt (half_lt_self hd)

lemma dir_three {F : Data → ℝ} {x : Data} (h : ContDiffAt ℝ 3 F x) :
    ContDiffAt ℝ 2 (dir F) x := (h.fderiv_right (by norm_num)).clm_apply contDiffAt_const

lemma dir_two {F : Data → ℝ} {x : Data} (h : ContDiffAt ℝ 2 F x) :
    ContDiffAt ℝ 1 (dir F) x := (h.fderiv_right (by norm_num)).clm_apply contDiffAt_const

end ChargeLimit.VectorLoop.MeshLimit
