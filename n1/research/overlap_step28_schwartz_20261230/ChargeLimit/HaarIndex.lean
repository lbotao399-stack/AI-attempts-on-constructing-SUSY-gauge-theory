import ChargeLimit.HaarChart

/-! The parity classes on the 2N torus distinguish all of the
links used for the change of variables, including N = 1. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

variable {N : ℕ+}

abbrev Edge (N : ℕ+) := Lattice N × Fin 4
abbrev Face := {q : Fin 4 × Fin 4 // q.1 < q.2}
abbrev Square (N : ℕ+) := Lattice N × Face

lemma six : Fintype.card Face = 6 := by decide

def edge (x : Lattice N) (i j : Fin 4) : Edge (N*2) := (fineSite x + unitStep i,j)

lemma stepped {x y : Lattice N} {i k : Fin 4}
    (h : fineSite x + unitStep i = fineSite y + unitStep k) : i = k := by
  by_contra hn
  have e := congrFun h i
  simp only [fineSite,unitStep,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hn,add_zero] at e
  have he := congrArg (ZMod.castHom (show 2 ∣ (N*2 : ℕ+).val from
    ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)) e
  simp only [map_add,map_one,map_natCast] at he
  push_cast at he
  rw [show (2:ZMod 2) = 0 from rfl,zero_mul,zero_mul] at he
  exact absurd he (by decide)

lemma edge_eq {x y : Lattice N} {i j k l : Fin 4} (h : edge x i j = edge y k l) :
    x = y ∧ i = k ∧ j = l := by
  obtain ⟨he,hj⟩ := Prod.mk.inj h
  have hi := stepped he
  subst k
  exact ⟨site_injective (add_right_cancel he),rfl,hj⟩

def straight (N : ℕ+) : Edge N ↪ Edge (N*2) where
  toFun p := edge p.1 p.2 p.2
  inj' := fun _ _ h => Prod.ext (edge_eq h).1 (edge_eq h).2.1

def transverse (N : ℕ+) : Square N ↪ Edge (N*2) where
  toFun p := edge p.1 p.2.val.1 p.2.val.2
  inj' := fun _ _ h => Prod.ext (edge_eq h).1
    (Subtype.ext (Prod.ext (edge_eq h).2.1 (edge_eq h).2.2))

lemma transverse_not {x : Lattice N} {i k : Fin 4} (h : k ≤ i) :
    edge x i k ∉ range (transverse N) := by
  rintro ⟨p,hp⟩
  have hh := p.2.property
  rw [(edge_eq hp).2.1,(edge_eq hp).2.2] at hh
  exact (not_lt_of_ge h) hh

lemma base_transverse (x : Lattice N) (i : Fin 4) :
    (fineSite x,i) ∉ range (transverse N) := by
  rintro ⟨p,hp⟩
  exact site_odd x p.1 p.2.val.1 (congrArg Prod.fst hp)

lemma base_straight (x : Lattice N) (i : Fin 4) :
    (fineSite x,i) ∉ range (straight N) := by
  rintro ⟨p,hp⟩
  exact site_odd x p.1 p.2 (congrArg Prod.fst hp)

end ChargeLimit.Haar
