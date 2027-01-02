import ExactContacts.Nested
import SectorGap.JetChoice

/-!
# Which words need their classical representatives changed?

Keep the word if each pair of gluinos either cannot return, by parity
on some axis, or reduces by deleting single runs. This predicate is
independent of colors, spin, and the cutoff. In particular every
subsequence obtained by a contraction still qualifies.
-/

noncomputable section
open LatticeGap SectorGap.LocalOrder SectorGap.LocalOrder.Blocks SectorGap.LocalOrder.Jets
namespace ExactContacts

def admissiblePair : Option Dirs → Option Dirs → Prop
  | some d, some f => (∃ μ, Odd (d.count μ + f.count μ)) ∨ Nested (d ++ f.reverse)
  | _, _ => True

def admissible (m : List Mark) : Prop :=
  m.Pairwise fun p q => admissiblePair p.2 q.2

def retained (l : List Factor) : Prop := admissible (l.map mark)

theorem retained_sublist {l k : List Factor} (h : retained l) (s : k.Sublist l) : retained k :=
  List.Pairwise.sublist (s.map mark) h

theorem retained_grouped {l : List Factor} (h : Wick.Grouped l) : retained l := by
  apply List.Pairwise.imp _ ((grouped_iff l).mpr h)
  rintro ⟨_,_|d⟩ ⟨_,_|f⟩ a <;> try exact trivial
  exact Or.inr (nested_common a)

theorem retained_short {l : List Factor} (h : wordWeight l ≤ 13) : retained l := by
  refine List.pairwise_map.mpr ?_
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p l ih =>
    change p.1.weight + wordWeight l ≤ 13 at h
    refine List.pairwise_cons.mpr ⟨?_,ih (by omega)⟩
    intro q v
    have t := Wick.letter_bound v
    rcases p with ⟨(_|⟨d,α⟩),i⟩ <;> rcases q with ⟨(_|⟨f,β⟩),j⟩ <;> try exact trivial
    simp only [Letter.weight] at h t
    by_cases b : d.length + f.length ≤ 2
    · exact Or.inr (nested_common (short_pair d f b))
    exact Or.inl (odd_count (by rw [Nat.odd_iff]; omega))

theorem pair_swap (p q : Option Dirs) (h : admissiblePair p q) : admissiblePair q p := by
  rcases p with _|d <;> rcases q with _|f <;> try exact trivial
  rcases h with ⟨μ,b⟩|k
  · exact Or.inl ⟨μ,by rwa [Nat.add_comm]⟩
  exact Or.inr (by simpa using k.reverse)

theorem admissible_reverse (m : List Mark) : admissible m.reverse ↔ admissible m := by
  unfold admissible
  rw [List.pairwise_reverse]
  exact ⟨List.Pairwise.imp (fun {_ _} h => pair_swap _ _ h),
    List.Pairwise.imp (fun {_ _} h => pair_swap _ _ h)⟩

theorem pair_permute (e : Axes) (p q : Option Dirs) (h : admissiblePair p q) :
    admissiblePair (p.map (List.map e)) (q.map (List.map e)) := by
  rcases p with _|d <;> rcases q with _|f <;> try exact trivial
  rcases h with ⟨μ,b⟩|k
  · refine Or.inl ⟨e μ,?_⟩
    simpa only [List.count_map_of_injective _ e e.injective] using b
  exact Or.inr (by simpa only [List.map_append,List.map_reverse] using k.map e)

theorem pair_permute_iff (e : Axes) (p q : Option Dirs) :
    admissiblePair (p.map (List.map e)) (q.map (List.map e)) ↔ admissiblePair p q := by
  refine ⟨fun h => ?_,pair_permute e p q⟩
  simpa [Option.map_map,Function.comp_def,List.map_map] using pair_permute e.symm _ _ h

theorem sequence_iff (r : Bool) (e : Axes) (l : List Factor) :
    admissible (Jets.sequence r e l) ↔ retained l := by
  cases r <;> simp only [Jets.sequence,Bool.false_eq_true,if_false,if_true,admissible_reverse]
  all_goals
    simp only [admissible,retained,List.pairwise_map,rename,mark,pair_permute_iff]

def retainedSpace : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor, retained l ∧ P = word l}

theorem grouped_le : Wick.groupedSpace ≤ retainedSpace := by
  refine Submodule.span_mono ?_
  rintro _ ⟨l,h,rfl⟩
  exact ⟨l,retained_grouped h,rfl⟩

theorem short_le {k : ℕ} (h : k ≤ 13) : rawDim k ≤ retainedSpace := by
  refine Submodule.span_mono ?_
  rintro _ ⟨l,_,b,rfl⟩
  exact ⟨l,retained_short (b.trans h),rfl⟩

end ExactContacts
