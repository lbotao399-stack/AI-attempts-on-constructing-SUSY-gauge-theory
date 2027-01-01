import ChargeLimit.GMTube

/-! Lipschitz control of the external curvature on a compact neighborhood, also giving the profile variation at zero shift. -/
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

structure Control (i j : Fin 4) (δ C : ℝ) : Prop where
  small : 0 < δ
  pos : 0 ≤ C
  smooth : ∀ p ∈ tube δ, ContDiffAt ℝ 3 (model i j) p
  lip : ∀ p ∈ tube δ, ∀ q ∈ tube δ,
    |dir (dir (model i j)) p - dir (dir (model i j)) q| ≤ C * ‖p-q‖

theorem control (i j : Fin 4) : ∃ δ C, Control i j δ C := by
  obtain ⟨δ,hd,hs⟩ := neighborhood i j
  have hh : LocallyLipschitzOn (tube δ) (dir (dir (model i j))) := by
    intro x hx
    obtain ⟨K,T,hT,hK⟩ := (dir_two (dir_three (hs x hx))).exists_lipschitzOnWith
    exact ⟨K,T,mem_nhdsWithin_of_mem_nhds hT,hK⟩
  obtain ⟨K,hK⟩ := hh.exists_lipschitzOnWith_of_compact (strip_compact.prod isCompact_Icc)
  refine ⟨δ,K,hd,K.coe_nonneg,hs,fun x hx y hy => ?_⟩
  simpa only [dist_eq_norm,Real.norm_eq_abs] using hK.dist_le_mul x hx y hy

lemma Control.origin (hc : Control i j δ C) (hp : p ∈ strip) : (p,0) ∈ tube δ :=
  ⟨hp,neg_nonpos.mpr hc.small.le,hc.small.le⟩

lemma Control.variation {q : Base} (hc : Control i j δ C) (hp : p ∈ strip) (hq : q ∈ strip) :
    |profile i j p - profile i j q| ≤ C * ‖p-q‖ := by
  rw [profile,profile,coefficient_dir i j (strip_safe hp),coefficient_dir i j (strip_safe hq),
    ← mul_sub,abs_mul]
  have h := hc.lip _ (hc.origin hp) _ (hc.origin hq)
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_left (norm_nonneg _)] at h
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |(1:ℝ)/2| ≤ 1)).trans h

end ChargeLimit.VectorLoop.MeshLimit
