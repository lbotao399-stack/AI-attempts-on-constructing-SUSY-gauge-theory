import Recon.Proof.FieldApprox
import Recon.Stmt.Swap

/-! # The node `SwapLimit` -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes

namespace Recon

/-- **The node `SwapLimit`.** First the limit in `g`, then the limit in `h`. -/
theorem swapLimit : SwapLimit := by
  intro T c P Q s H h g sp v
  have z0 (v : T.U.smooth) : T.U.energy 0 v = v := by simp [PoincareRep.energy]
  obtain ⟨u, hu, cu⟩ := exists_cut h
  obtain ⟨w, hw, cw⟩ := exists_cut g
  have one (t : ℝ) (ht : 0 < t) (v : T.U.smooth) : T.field P (u t) (T.field Q g v) = s • T.field Q g (T.field P (u t) v) := by
    refine Subtype.ext ?_
    have a := field_lim_vector c.laws P (u t) (fun k => field_lim_energy c.laws Q hw v k) 0
    simp only [z0] at a
    refine tendsto_nhds_unique a (((field_lim c.laws Q hw (T.field P (u t) v)).const_smul s).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (congrArg Subtype.val (H (u t) (w r) (cu t ht).1 (cw r hr).1
      (fun x hx y hy => sp x ((cu t ht).2 hx) y ((cw r hr).2 hy)) v)).symm
  refine Subtype.ext ?_
  have a := field_lim_vector c.laws Q g (fun k => field_lim_energy c.laws P hu v k) 0
  simp only [z0] at a
  refine tendsto_nhds_unique (field_lim c.laws P hu (T.field Q g v)) ((a.const_smul s).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (congrArg Subtype.val (one r hr v)).symm

example : SwapLimit := swapLimit

end Recon
