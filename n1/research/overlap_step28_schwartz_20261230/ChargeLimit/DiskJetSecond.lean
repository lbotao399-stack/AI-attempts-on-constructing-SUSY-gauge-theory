import ChargeLimit.DiskJetPhysical

/-! Identification of the coefficient with the Hessian of the actual Pfaffian logarithm for every cut. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Massless

open ComplexLink (Domain family)
open DiskJet (Region logarithm coefficient Second)
open Thermal.Vacuum (logPf curvature)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {t : ℝ} {z : ℂ}

lemma axis (cut : Lattice N) (A : Tree.Links N) :
    Tendsto (fun t : ℝ => increment cut A t / t^2) (𝓝[≠] 0)
      (𝓝 (curvature cut (Tree.lift A))) := by
  obtain ⟨c,hc⟩ := Paper.smooth_cutoff
  have hk := Tree.lifted A
  have he := Thermal.Vacuum.quadratic
    (Thermal.Vacuum.smooth hc (Thermal.Model.lifted A) hk cut)
    (Thermal.Vacuum.stationary hc hk cut)
  simp only [hk.cold] at he
  exact he

theorem second (cut : Lattice N) (A : Tree.Links N) :
    Second (value cut A) ↑(curvature cut (Tree.lift A)) := by
  obtain ⟨D⟩ := ComplexLink.exists_domain
  have he : Tendsto (fun t : ℝ => ComplexLink.length A * |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using! (((continuous_const (y:=ComplexLink.length A)).mul continuous_abs).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  apply ((Complex.continuous_ofReal.tendsto _).comp (axis cut A)).congr'
  filter_upwards [he.eventually (gt_mem_nhds D.pos)] with t ht
  rw [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_pow,real_value D cut ht]

theorem leading (cut : Lattice N) (A : Tree.Links N) :
    coefficient (value cut A) 0 = 0 ∧ coefficient (value cut A) 1 = 0 ∧
    coefficient (value cut A) 2 = ↑(curvature cut (Tree.lift A)) := by
  obtain ⟨T⟩ := uniform
  exact ⟨zero cut A,DiskJet.match_terms (T.bounded cut A) (zero cut A) (second cut A)⟩

end ChargeLimit.Massless
