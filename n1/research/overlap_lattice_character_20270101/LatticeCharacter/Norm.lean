import LatticeCharacter.States

/-! A common adjoint word turns the compact real-time vacuum identities into a Hilbert norm identity. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag.FieldNodes
namespace LatticeCharacter

variable {T : Theory} {c : Module.End ℂ T.L}

def Preserves (T : Theory) (a : Module.End ℂ T.L) : Prop :=
  ∀ w, compact w → vev T (replace a w) = vev T w

theorem same_adjoint (h : Fields T) (hc : ∀ V, c (T.star V) = T.star (c V))
    {w : List (T.L × Test)} (hw : compact w) :
    ∃ u, compact u ∧
      (∀ v x : T.U.smooth, ⟪(wop T w v : T.H),(x : T.H)⟫_ℂ =
        ⟪(v : T.H),(wop T u x : T.H)⟫_ℂ) ∧
      (∀ v x : T.U.smooth, ⟪(wop T (replace c w) v : T.H),(x : T.H)⟫_ℂ =
        ⟪(v : T.H),(wop T (replace c u) x : T.H)⟫_ℂ) := by
  induction w with
  | nil => exact ⟨[], by simp [compact], fun _ _ => rfl, fun _ _ => rfl⟩
  | cons p w ih =>
    obtain ⟨u,hu,eu,ec⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem p hq))
    refine ⟨u ++ [(T.star p.1,LatticeDag.FieldNodes.cj p.2)],?_,?_,?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hu q hq
      rw [List.mem_singleton.mp hq]
      exact (hw p List.mem_cons_self).comp_left (g := conj) (map_zero _)
    · intro v x
      rw [wop_cons,wop_append,Module.End.mul_apply,Module.End.mul_apply,field_left h,eu]
      rfl
    · intro v x
      simp only [replace,List.map_cons,List.map_append,List.map_nil,hc]
      rw [wop_cons,wop_append,Module.End.mul_apply,Module.End.mul_apply,field_left h]
      exact ec v _

theorem preserves_norm (h : Fields T) (hc : ∀ V, c (T.star V) = T.star (c V))
    (p : Preserves T c) {w : List (T.L × Test)} (hw : compact w) :
    ‖(state T (replace c w) : T.H)‖ = ‖(state T w : T.H)‖ := by
  obtain ⟨u,hu,eu,ec⟩ := same_adjoint h hc hw
  have e := p (u ++ w) (by simp only [compact,List.forall_mem_append]; exact ⟨hu,hw⟩)
  change ⟪(T.Ω : T.H),(wop T (replace c (u ++ w)) T.Ω : T.H)⟫_ℂ =
    ⟪(T.Ω : T.H),(wop T (u ++ w) T.Ω : T.H)⟫_ℂ at e
  have app : replace c (u ++ w) = replace c u ++ replace c w := List.map_append
  rw [app,wop_append,wop_append,Module.End.mul_apply,Module.End.mul_apply,← ec,← eu,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (Complex.ofReal_injective
    (by simpa only [state,Complex.ofReal_pow] using e))

end LatticeCharacter

#print axioms LatticeCharacter.same_adjoint
#print axioms LatticeCharacter.preserves_norm
