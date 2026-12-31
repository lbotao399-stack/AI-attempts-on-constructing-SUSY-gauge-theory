import LatticeCharacter.States

/-! Testing on arbitrary compact suffixes is faithful for a single field. Cyclicity is used at its own energy order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag.FieldNodes
namespace LatticeCharacter

variable {T : Theory}

theorem zero_on_words (h : Fields T) {V : T.L} {f : Test}
    (z : ∀ w : List (T.L × Test), compact w → T.field V f (state T w) = 0) :
    T.field V f = 0 := by
  have dense (v) (hv : v ∈ T.localVectors) : T.field V f v = 0 := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w,hw,rfl⟩ := hv
      exact z w hw
    | zero => exact map_zero _
    | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
    | smul _ _ _ a => rw [map_smul,a,smul_zero]
  obtain ⟨N,bd⟩ := h.field_bound V
  obtain ⟨C,s,bc⟩ := bd 0
  let D := C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f
  apply LinearMap.ext
  intro v
  change T.field V f v = 0
  by_contra ne
  have pos : 0 < ‖(T.field V f v : T.H)‖ := norm_pos_iff.mpr fun e => ne (Subtype.ext e)
  have pd : 0 < |D| + 1 := by positivity
  obtain ⟨u,hu,sm⟩ := h.cyclic v N (‖(T.field V f v : T.H)‖ / (|D| + 1)) (div_pos pos pd)
  have bound := bc f (v-u)
  rw [map_sub,dense u hu,sub_zero,zero_add] at bound
  simp only [PoincareRep.energy,pow_zero,Module.End.one_apply] at bound
  have lift : D ≤ |D| + 1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  exact (not_lt.mpr (bound.trans (mul_le_mul_of_nonneg_right lift (norm_nonneg _))))
    (by rw [mul_comm]; exact (lt_div_iff₀ pd).mp sm)

theorem label_of_states (h : Fields T) (inj : FieldInjective T)
    {a b : Module.End ℂ T.L} (onto : Surjective b)
    (agree : ∀ w : List (T.L × Test), compact w → state T (replace a w) = state T (replace b w)) :
    a = b := by
  ext V
  apply sub_eq_zero.mp
  apply inj
  intro f hf
  apply zero_on_words h
  intro w hw
  choose i hi using onto
  let v := w.map fun p => (i p.1,p.2)
  have hv : compact v := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact hw q hq
  have e := agree ((V,f) :: v) (by simp only [compact,List.forall_mem_cons]; exact ⟨hf,hv⟩)
  change T.field (a V) f (state T (replace a v)) =
    T.field (b V) f (state T (replace b v)) at e
  have bv : replace b v = w := by simp [replace,v,Function.comp_def,hi]
  rw [agree v hv,bv] at e
  rw [map_sub,LinearMap.sub_apply,LinearMap.sub_apply,e,sub_self]

end LatticeCharacter

#print axioms LatticeCharacter.zero_on_words
#print axioms LatticeCharacter.label_of_states
