import ToVSMove
import ToVSSlot

/-! Transfer a compact smear to a translated word and take the test limit there. -/
noncomputable section
open Set
open GoT GoT.Theory GoT.Deriv
namespace EuclideanTotal
variable {T : Theory} {s : Set T.L} {d : Set Test}

theorem field_gen (r : LocalCore.Translations T) (b : ZeroEstimate T)
    (hd : ∀ f : Test, HasCompactSupport f → f ∈ closure d)
    (p : List (s × d)) (x : E4) {V : T.L} (hV : V ∈ Submodule.span ℂ s)
    (f : Test) (hf : HasCompactSupport f) :
    (T.field V f (T.U.move x (ket T s d p)) : T.H) ∈ hull T s d := by
  induction hV using Submodule.span_induction with
  | mem V hv =>
    have a : MapsTo (fun h : Test => T.U.trans x (T.field V h (ket T s d p)))
        d (hull T s d : Set T.H) := by
      intro h hh
      exact gen (T := T) (s := s) (d := d) ((⟨V,hv⟩,⟨h,hh⟩)::p) x
    have e := a.closure_left ((T.U.trans x).continuous.comp (slot_zero b V (ket T s d p)))
      (Submodule.isClosed_topologicalClosure _)
      (hd (tr (-x) f) (OddLocal.compact_tr f hf _))
    have eq := r.field_trans V x (tr (-x) f) f (by intro y; simp) (ket T s d p)
    exact eq ▸ e
  | zero => simp
  | add y z _ _ i j =>
    simp only [map_add,LinearMap.add_apply,Submodule.coe_add]
    exact (hull T s d).add_mem i j
  | smul a y _ i =>
    simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul]
    exact (hull T s d).smul_mem a i

theorem field_move (r : LocalCore.Translations T) (b : ZeroEstimate T)
    (hs : Submodule.span ℂ s = ⊤) (hd : ∀ f : Test, HasCompactSupport f → f ∈ closure d)
    (V : T.L) (f : Test) (hf : HasCompactSupport f) {v : T.U.smooth} (hv : v ∈ moving T s d) :
    (T.field V f v : T.H) ∈ hull T s d := by
  unfold moving at hv
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨p,x,rfl⟩ := h
    exact field_gen r b hd p x (hs.symm ▸ Submodule.mem_top) f hf
  | zero => simp
  | add x y _ _ i j =>
    rw [map_add,Submodule.coe_add]
    exact (hull T s d).add_mem i j
  | smul a x _ i =>
    rw [map_smul,Submodule.coe_smul]
    exact (hull T s d).smul_mem a i

#print axioms EuclideanTotal.field_gen
#print axioms EuclideanTotal.field_move
end EuclideanTotal
