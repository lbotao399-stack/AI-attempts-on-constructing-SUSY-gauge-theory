import Recon.Stmt.Lorentz

/-! # The node `LabelPoly`

A label lies in a finite-dimensional invariant space. The coordinates of a turned label are polynomials by `Ops.rot_poly`. -/

noncomputable section

open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- **The node `LabelPoly`.** -/
theorem labelPoly : LabelPoly Label := by
  intro o V
  obtain ⟨X, _, hV, hX⟩ := o.finite V
  let b := Module.finBasis ℂ X
  choose c hc using fun i => LinearMap.exists_extend (b.coord i)
  choose p hp using fun i => o.rot_poly V (c i)
  refine ⟨_, fun i => (b i : Label), p, fun A B => ?_⟩
  have e := congrArg Subtype.val (b.sum_repr ⟨o.rot (A, B) V, hX _ _ hV⟩)
  rw [Submodule.coe_sum] at e
  refine e.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [← hp i A B, Submodule.coe_smul]
  exact congrArg (· • (b i : Label)) (LinearMap.congr_fun (hc i) ⟨o.rot (A, B) V, hX _ _ hV⟩).symm

end Recon
