import LatticeDag.XiKernel
import Recon.Proof.MotionVars

/-! # The node `RigidGram`

Both scalar products are correlation functions of the same letters.
After the change of variables the points of one are the moved points of the other. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

open WordSpaceForm Motion

/-- **The node `RigidGram`.** -/
theorem rigidGram : RigidGram Label := by
  intro S G o ax K A B y hA hB F F' L L' pF pF' pL pL' rF rL
  obtain ⟨f', t', e, i⟩ := gram_letters ax K rF rL pF' pL'
  have mv (j : ℕ) : two F.length (cj (cj A), cj (cj B), FieldNodes.flip (FieldNodes.flip y)) (A, B, y) j = ((A, B, y) : Mv) := by
    rw [cj_twice, cj_twice, FieldNodes.flip_flip, two, ite_self]
  simp only [mv] at e i
  obtain ⟨R, hR⟩ := Xi.exists_rotation A B hA hB
  have t := timeOrdered (ordered_append o pF pL)
  rw [i, K.inner_cls F _ L pF pL (reflected o F), smeared_moved ax.points _ t' (fun _ => R) (fun _ => y) fun j x => e j x (R x) (hR x), val,
    ax.points.kernel _ _ _ t]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  by_cases z : ∏ j, ((rw' o F ++ L).get j).2 (x j) = 0
  · rw [z, mul_zero, mul_zero]
  · have inj := inj_of_mem t (mem_of_prod z)
    congr 1
    exact (ax.trans _ y (fun j => R (x j)) _ (R.injective.comp inj)).trans (ax.rot.covariant _ A B hA hB x _ inj (fun j => hR (x j)) _)

end Recon
