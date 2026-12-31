import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-! On a finite-dimensional family of bounded sequences a single
finite set of coordinates bounds the sup norm within a factor two.
In the application the space depends on the lattice geometry and
the panel. It is independent of the unknown expectation values. -/
noncomputable section
open Set Metric
namespace ChargeLimit.Ordered

abbrev Readings := BoundedContinuousFunction ℕ ℂ

theorem norming (U : Submodule ℂ Readings) [FiniteDimensional ℂ U] :
    ∃ s : Finset ℕ, ∀ f ∈ U, ∀ C : ℝ, 0 ≤ C → (∀ i ∈ s, ‖f i‖ ≤ C) → ‖f‖ ≤ 2 * C := by
  letI := FiniteDimensional.proper ℂ U
  let V (i : ℕ) := {f : U | 1/2 < ‖f.val i‖}
  have ho (i : ℕ) : IsOpen (V i) := by
    have hc : Continuous (fun f : U => f.val i) :=
      continuous_subtype_val.eval continuous_const
    exact isOpen_lt continuous_const hc.norm
  have hc : sphere (0:U) 1 ⊆ ⋃ i, V i := by
    intro f hf
    rw [mem_sphere_zero_iff_norm] at hf
    rw [mem_iUnion]
    by_contra hn
    have hu : ‖f.val‖ ≤ 1/2 :=
      (BoundedContinuousFunction.norm_le (by norm_num)).mpr
        fun i => le_of_not_gt fun hi => hn ⟨i,hi⟩
    exact (show ¬ (1:ℝ) ≤ 1/2 by norm_num) (hf.symm.trans_le hu)
  obtain ⟨s,hs⟩ := (isCompact_sphere _ _).elim_finite_subcover V ho hc
  refine ⟨s,fun f hf C hC hb => ?_⟩
  by_cases hz : f = 0
  · rw [hz,norm_zero]; positivity
  have hn := norm_pos_iff.mpr hz
  let u : U := (‖f‖:ℂ)⁻¹ • (⟨f,hf⟩:U)
  have hu : u ∈ sphere (0:U) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp only [u,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le]
    exact inv_mul_cancel₀ hn.ne'
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hu)
  obtain ⟨him,ha⟩ := mem_iUnion.mp hi
  change 1/2 < ‖((‖f‖:ℂ)⁻¹ • f) i‖ at ha
  rw [BoundedContinuousFunction.smul_apply,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hn.le,lt_inv_mul_iff₀ hn] at ha
  linarith [hb i him]

end ChargeLimit.Ordered
