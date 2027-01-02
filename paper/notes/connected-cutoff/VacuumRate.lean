import TileExpansion
import TileGrowth
import VacuumCellZero
import VacuumContactLimit

/-! # Deriving the diagonal bound from an empty-word Ward limit

The two orders of radii play different roles. First extract the
constant in one fixed cell from the iterated limit. Only then put
the radii equal in the finite-range quadratic estimate.
-/
namespace Paper
open Filter MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
local notation "Test" => 𝓢(Space,ℂ)

namespace VacuumForm

theorem diagonal_of_curry {B : Test →ₗ[ℝ] Test →ₗ[ℝ] ℝ} (hB : VacuumForm B)
    (conserved : ∀ f : Test, HasCompactSupport f → tileReal f →
      ∀ g h, IsChargeSequence g → IsChargeSequence h →
      ∀ᶠ R in atTop, B f (g R) = B f (h R))
    (hzero : Tendsto (fun r : ℕ × ℕ => B (chargeSequence r.1) (chargeSequence r.2))
      (atTop.curry atTop) (𝓝 0)) {h : ℕ → Test} (hh : IsChargeSequence h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, B (h R) (h R) ≤ C * ((R:ℝ)+1) := by
  obtain ⟨φ,hφ⟩ := spatial_partition
  have hc (s : ℝ) (hs : s ∈ tsupport (chargeTimeBump.normed volume)) :
      |s| ≤ ((2:ℕ):ℝ) := by
    rw [chargeTimeBump.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right] at hs
    norm_num
    exact hs
  obtain ⟨L₀,e₀,h₀⟩ := tile_expansion
    (chargeTimeBump.hasCompactSupport_normed (μ:=volume)) chargeTimeBump.contDiff_normed
    chargeSpatialBump.hasCompactSupport chargeSpatialBump.contDiff hφ 2 hc
  have hz := h₀.vacuum_cell_zero hB hzero
  obtain ⟨b,ht,hi,_,hb,he⟩ := hh.profiles
  have htt := chargeTimeTest_smooth h
  have hbb := spatial_profile_smooth (h:=h) hi (he 0)
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn (f:=id) continuousOn_id
  obtain ⟨M,hM⟩ := exists_nat_gt C
  have hm (s : ℝ) (hs : s ∈ tsupport (chargeTimeTest h)) : |s| ≤ M :=
    (hC s hs).trans hM.le
  have hr := hB.cell_row_zero hφ conserved hz ht htt hi M hm
  obtain ⟨L,e,hx⟩ := tile_expansion ht htt hb hbb hφ M hm
  have heq : h = chargeSequenceOf ht hb htt hbb := by
    funext R
    ext x
    exact congrFun (he R) x
  rw [heq]
  exact hx.linear_bound hB hb hbb hr

end VacuumForm

namespace IsWightman

theorem vacuum_bound_from_ward {T : QuantumTheory} (hw : IsWightman T)
    (Ω : T.domain) (hΩ : (Ω:T.H) = T.vacuum) (z y : ℂ) (α : Fin 2)
    (hc : ∀ (f : Test) (df : Fin 4 → Test),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∑ μ, T.supercurrent z y μ (Fin.castAdd 2 α) (df μ) = 0)
    (hm : Tendsto (T.mixedRegulated z y chargeSequence chargeSequence α α Ω Ω)
      (atTop.curry atTop) (𝓝 (2 * ∑ μ, sigma μ α α * ⟪(Ω:T.H), T.momentum μ Ω⟫_ℂ)))
    {h : ℕ → Test} (hh : IsChargeSequence h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ,
      (T.mixedRegulated z y h h α α Ω Ω (R,R)).re ≤ C * ((R:ℝ)+1) := by
  obtain ⟨C,hC,H⟩ := (hw.vacuumForm_spec Ω z y α hΩ).diagonal_of_curry
    (fun _ hf hr _ _ hg hk => hw.vacuumForm_conserved Ω z y α hc hf hr hg hk)
    (hw.vacuumForm_curry Ω z y α hΩ hm) hh
  refine ⟨C,hC,fun R => ?_⟩
  rw [← hw.vacuumForm_mixed Ω z y α hh hh]
  exact H R

end IsWightman
end
end Paper
