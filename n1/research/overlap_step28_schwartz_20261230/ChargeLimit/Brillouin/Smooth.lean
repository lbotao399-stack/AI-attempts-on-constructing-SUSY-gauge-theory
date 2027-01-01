import ChargeLimit.Brillouin.Zone

/-! The free squared singular value is smooth through zero. Its logarithm will be estimated separately. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}

def wave (p : Space) := phase (angle p)

theorem smooth : ContDiff ℝ ∞ symbol := by
  have hw : ContDiff ℝ ∞ wave := by
    have hc := Infrared.cast_smooth
    unfold wave phase angle
    apply contDiff_pi.mpr
    intro i
    simp only [Pi.smul_apply,smul_eq_mul]
    fun_prop
  refine contDiff_iff_contDiffAt.mpr fun p => ?_
  have hu : Dispersion.Unitary (wave p) := Dispersion.phase_unitary _
  have hh := Infrared.radius_smooth hw.contDiffAt hu
  have hm := Infrared.mass_smooth.contDiffAt.comp p hw.contDiffAt
  exact (contDiffAt_const.add (hm.div hh hu.pos.ne')).div_const _

theorem lipschitz : ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ closedCube, ∀ q ∈ closedCube,
    |symbol p - symbol q| ≤ C * ‖p-q‖ := by
  have hh : LocallyLipschitzOn (closedBall (0 : Space) 1) symbol := by
    intro x _
    have h := smooth.contDiffAt (x:=x) |>.of_le
      (WithTop.coe_le_coe.mpr (le_top (a:=(1:ENat))))
    obtain ⟨K,T,hT,hK⟩ := h.exists_lipschitzOnWith
    exact ⟨K,T,mem_nhdsWithin_of_mem_nhds hT,hK⟩
  obtain ⟨K,hK⟩ := hh.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
  have hb {p : Space} (hp : p ∈ closedCube) : p ∈ closedBall (0 : Space) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact radius hp
  exact ⟨K,K.coe_nonneg,fun x hx y hy => by
    simpa only [dist_eq_norm,Real.norm_eq_abs] using hK.dist_le_mul x (hb hx) y (hb hy)⟩

end ChargeLimit.Brillouin
