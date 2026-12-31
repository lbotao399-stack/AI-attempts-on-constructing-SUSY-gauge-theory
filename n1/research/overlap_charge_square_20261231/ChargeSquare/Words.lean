import ChargeSquare.Orbit

/-! The vacuum orbit of a word is killed by a finite power, depending on the word. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open LatticeDag.Charges
variable {T : Theory} {Z : Module.End ℂ T.U.smooth} {D : Module.End ℂ T.L}

theorem word_killed (h0 : Z T.Ω = 0)
    (move : ∀ V h, Z * T.field V h = T.field V h * Z + T.field (D V) h)
    (kill : ∀ V, Killed D V) (l : List (T.L × Test)) :
    Killed Z ((l.map fun p => T.field p.1 p.2).prod T.Ω) := by
  induction l with
  | nil => exact ⟨1, by simpa using h0⟩
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    exact insert (T.field.flip p.2) (fun V => move V p.2) (kill p.1) ih

theorem local_killed (h0 : Z T.Ω = 0)
    (move : ∀ V h, Z * T.field V h = T.field V h * Z + T.field (D V) h)
    (kill : ∀ V, Killed D V) (u : T.U.smooth) (hu : u ∈ T.localVectors) : Killed Z u := by
  refine Submodule.span_induction (p := fun v _ => Killed Z v) ?_ ⟨0,by simp⟩
    (fun _ _ _ _ a b => sum_killed a b) ?_ hu
  · rintro _ ⟨l, -, rfl⟩
    exact word_killed h0 move kill l
  · rintro c v _ ⟨k,hk⟩
    exact ⟨k,by rw [map_smul,hk,smul_zero]⟩

end ChargeSquare

#print axioms ChargeSquare.word_killed
#print axioms ChargeSquare.local_killed
