import ExactContacts.Retained

/-!
# A finite-lattice restriction that eventually acts as the identity

An odd return is impossible also on the smallest even torus. For a
nested return require the separate inequalities on the four axes.
There is no restriction on pure curvature words or on one gluino.
-/

noncomputable section
open scoped Classical
open LatticeGap LatticeDag.Symmetry SectorGap.LocalOrder SectorGap.LocalOrder.Blocks
open SectorGap.LocalOrder.Jets
namespace ExactContacts

def fitsPair (n : ℕ) : Option Dirs → Option Dirs → Prop
  | some d, some f => (∃ μ, Odd (d.count μ + f.count μ)) ∨
      (Nested (d ++ f.reverse) ∧ ∀ μ, d.count μ + f.count μ < n)
  | _, _ => True

def fits (n : ℕ) (m : List Mark) : Prop :=
  m.Pairwise fun p q => fitsPair n p.2 q.2

variable {n t : ℕ}

theorem fits_mono {l : List Factor} (h : fits n (l.map mark)) (d : n ≤ t) :
    fits t (l.map mark) := by
  apply List.Pairwise.imp _ h
  rintro ⟨_,_|p⟩ ⟨_,_|q⟩ b <;> try exact trivial
  exact b.imp_right fun v => ⟨v.1,fun μ => lt_of_lt_of_le (v.2 μ) d⟩

theorem fits_retained {l : List Factor} (h : fits n (l.map mark)) : retained l := by
  apply List.Pairwise.imp _ h
  rintro ⟨_,_|p⟩ ⟨_,_|q⟩ b <;> try exact trivial
  exact b.imp_right And.left

theorem fits_short {l : List Factor} (h : retained l) (d : wordWeight l < 6 + 2*n) :
    fits n (l.map mark) := by
  apply List.pairwise_map.mpr
  have a := List.pairwise_map.mp h
  clear h
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p l ih =>
    change p.1.weight + wordWeight l < 6 + 2*n at d
    obtain ⟨b,c⟩ := List.pairwise_cons.mp a
    refine List.pairwise_cons.mpr ⟨?_,ih (by omega) c⟩
    intro q u
    have v := Wick.letter_bound u
    specialize b q u
    rcases p with ⟨(_|⟨p,α⟩),i⟩ <;> rcases q with ⟨(_|⟨q,β⟩),j⟩ <;> try exact trivial
    simp only [Letter.weight] at d v
    exact b.imp_right fun k => ⟨k,fun μ => lt_of_le_of_lt
      (Nat.add_le_add (List.count_le_length ..) (List.count_le_length ..))
        (show p.length + q.length < n by omega)⟩

theorem fits_swap (p q : Option Dirs) (h : fitsPair n p q) : fitsPair n q p := by
  rcases p with _|d <;> rcases q with _|f <;> try exact trivial
  rcases h with ⟨μ,b⟩|⟨k,r⟩
  · exact Or.inl ⟨μ,by rwa [Nat.add_comm]⟩
  exact Or.inr ⟨by simpa using k.reverse,fun μ => by rw [Nat.add_comm]; exact r μ⟩

theorem fits_reverse (m : List Mark) : fits n m.reverse ↔ fits n m := by
  unfold fits
  rw [List.pairwise_reverse]
  exact ⟨List.Pairwise.imp (fun {_ _} h => fits_swap _ _ h),
    List.Pairwise.imp (fun {_ _} h => fits_swap _ _ h)⟩

theorem fits_permute (e : Axes) (p q : Option Dirs) (h : fitsPair n p q) :
    fitsPair n (p.map (List.map e)) (q.map (List.map e)) := by
  rcases p with _|d <;> rcases q with _|f <;> try exact trivial
  rcases h with ⟨μ,b⟩|⟨k,r⟩
  · refine Or.inl ⟨e μ,?_⟩
    simpa only [List.count_map_of_injective _ e e.injective] using b
  refine Or.inr ⟨by simpa only [List.map_append,List.map_reverse] using k.map e,fun ν => ?_⟩
  obtain ⟨μ,rfl⟩ := e.surjective ν
  simpa only [List.count_map_of_injective _ e e.injective] using r μ

theorem fits_permute_iff (e : Axes) (p q : Option Dirs) :
    fitsPair n (p.map (List.map e)) (q.map (List.map e)) ↔ fitsPair n p q := by
  refine ⟨fun h => ?_,fits_permute e p q⟩
  simpa [Option.map_map,Function.comp_def,List.map_map] using fits_permute e.symm _ _ h

theorem fits_sequence (r : Bool) (e : Axes) (l : List Factor) :
    fits n (Jets.sequence r e l) ↔ fits n (l.map mark) := by
  cases r <;> simp only [Jets.sequence,Bool.false_eq_true,if_false,if_true,fits_reverse]
  all_goals simp only [fits,List.pairwise_map,rename,mark,fits_permute_iff]

end ExactContacts
