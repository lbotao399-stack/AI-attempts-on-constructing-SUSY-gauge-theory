import Recon.Stmt.Lorentz
import LatticeGap.Checks.Dim

/-! # The node `LabelPoly`

The labels of one dimension are a finite-dimensional invariant space. The coordinates of a turned label are polynomials by `Ops.rot_poly`. -/

noncomputable section

open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

/-- **The node `LabelPoly`.** -/
theorem labelPoly : LabelPoly := by
  intro o V
  obtain ⟨n, hn⟩ := label_exists_dim V
  let b := Module.finBasis ℂ (LatticeGap.Label.dim n)
  choose c hc using fun i => LinearMap.exists_extend (b.coord i)
  choose p hp using fun i => o.rot_poly V (c i)
  refine ⟨_, fun i => (b i : Label), p, fun A B => ?_⟩
  have e := congrArg Subtype.val (b.sum_repr ⟨o.rot (A, B) V, o.rot_dim _ _ _ hn⟩)
  rw [Submodule.coe_sum] at e
  refine e.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← hp i A B, Submodule.coe_smul]
  exact congrArg (· • (b i : Label)) (LinearMap.congr_fun (hc i) ⟨o.rot (A, B) V, o.rot_dim _ _ _ hn⟩).symm

example : LabelPoly := labelPoly

end Recon
