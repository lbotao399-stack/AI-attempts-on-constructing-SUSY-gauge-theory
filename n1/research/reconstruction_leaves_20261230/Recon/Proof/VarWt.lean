import Recon.Proof.WeightTools

/-!
# The primitive of a variation of a given weight

The part of weight `(l, r + 1)` of a primitive is again a primitive.
-/

noncomputable section

open GoT.Theory GoT.WardLib LatticeGap LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Free

theorem varWt : VarWt := by
  intro T sp ro lr n l r V hV w
  obtain ⟨Y, hY, rfl⟩ := hV
  obtain ⟨S, S', a, a', one, wt⟩ := project sp ro n l (r + 1)
  refine ⟨_, Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (ro.rot_dim _ _ _ hY), wt Y hY, ?_⟩
  simp only [map_sum, map_smul, db_rot lr, w _ _, smul_smul, ← Finset.sum_smul]
  refine (one_smul ℂ _).symm.trans ?_
  rw [← one]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [ch, ch, _root_.zpow_add_one, Units.val_mul]; ring

example : VarWt := varWt

end Recon.Free
