import Recon.Proof.WeightTools

/-!
# The primitive of a scalar variation

The part of right weight one of a primitive is again a primitive. The average over the left rotations keeps the weight and moves it by a closed field.
-/

noncomputable section

open GoT.Theory GoT.WardLib LatticeGap LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Free

theorem primitive : Mean → Primitive := by
  intro mean T sp ro lr n V hV inv
  obtain ⟨Y, hY, rfl⟩ := hV
  haveI := sp.dim_finite n
  obtain ⟨S, a, one, wt⟩ := projector (right_poly ro) (T.dim n) (fun A v hv => ro.rot_dim _ _ _ hv) 1
  let Y₁ := ∑ z ∈ S, a z • right T (Sl2.dg z) Y
  have m₁ : Y₁ ∈ RWt T n 1 := ⟨Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (ro.rot_dim _ _ _ hY), wt Y hY⟩
  have d₁ : T.δb 0 Y₁ = T.δb 0 Y := by
    simp only [Y₁, map_sum, map_smul, right_apply, db_rot lr, inv, smul_smul, ← Finset.sum_smul]
    simp only [ch, zpow_one] at one
    rw [one, one_smul]
  haveI := rw_finite sp n 1
  obtain ⟨Y', m', k, fix⟩ := mean T.L (left T) (left_poly ro) (RWt T n 1) (LinearMap.ker (T.δb 0)) inferInstance (fun A v => rw_left ro A) Y₁ m₁
    fun A => by rw [LinearMap.mem_ker, map_sub, left_δb lr, d₁, left_apply, inv, sub_self]
  refine ⟨Y', m'.1, ⟨fix, weight_iff fun z => by have := m'.2 z; rwa [zpow_one, ← pow_one (z : ℂ)] at this⟩, ?_⟩
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at k
  rw [k, d₁]

example : Mean → Primitive := primitive

end Recon.Free
