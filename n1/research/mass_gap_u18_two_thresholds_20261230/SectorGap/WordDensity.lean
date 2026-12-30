import LatticeDag.SectorNodes
import WardDag.Model

/-!
# Countable topology from the physical word bounds

The countable combinations from the construction graph work in every
sector. Apply that theorem in the chosen theory with the identity
realization. Only the zeroth norm is needed before passing back to words.
-/

noncomputable section
open GoT GoT.Ward LatticeGap LatticeDag.Sectors Set
open scoped Topology

namespace SectorGap.Register
variable {T : Theory}

theorem label_spaces (h : SYM T) : LabelSpaces T :=
  ⟨h.dim_mono,h.dim_finite,h.dim_top,h.der_dim,h.star_dim⟩

theorem word_fields (h : SYM T) : Fields (whole T).theory :=
  ⟨h.vacuum_norm,h.vacuum_trans,h.field_bound,h.field_star,h.field_der,h.field_trans,h.cyclic⟩

theorem hilbert_separable (h : SYM T) (M : Model T) :
    TopologicalSpace.SeparableSpace T.H := by
  obtain ⟨A,hA,_,hd⟩ := countableWords T (label_spaces h)
  let u : Combo T → T.H := fun w => (vec (whole T) w : T.H)
  refine ⟨⟨u '' A,hA.image u,Dense.of_closure ?_⟩⟩
  have hs : Dense (T.U.smooth : Set T.H) := M.smooth ▸ M.J.resolution.dense
  apply hs.mono
  intro x hx
  let v : T.U.smooth := ⟨x,hx⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨w,hw,e⟩ := hd (whole T) (word_fields h) v 0 ε hε
  refine ⟨u w,⟨w,hw,rfl⟩,?_⟩
  rw [dist_eq_norm]
  simpa only [PoincareRep.energy,pow_zero,Module.End.one_apply,Submodule.coe_sub] using e

theorem hilbert_countable (h : SYM T) (M : Model T) :
    TopologicalSpace.SecondCountableTopology T.H := by
  letI := hilbert_separable h M
  exact UniformSpace.secondCountable_of_separable T.H

#print axioms SectorGap.Register.hilbert_separable
#print axioms SectorGap.Register.hilbert_countable

end SectorGap.Register
