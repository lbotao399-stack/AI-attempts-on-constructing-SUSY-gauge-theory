import CanonicalBlocks.AtMode

/-! The complete finite list of surviving symbols, including scalar branches. Each stage removes exactly the inspected mode from the raw remainder. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys

variable {F : Type} [DecidableEq F]

def reduceModes : List F → List (F × Bool) → series F
  | [],_ => [(1,[])]
  | i::m,w => combine (sign i w) (terms i (normal (bits i w))) (reduceModes m (away i w))

def reduce (w : List (F × Bool)) := reduceModes (w.map Prod.fst).dedup w

theorem retained (m : List F) (w : List (F × Bool)) {u : ℂ × List (F × Bool)}
    (h : u ∈ reduceModes m w) :
    u.2 ⊆ w ∧ u.2.Nodup := by
  induction m generalizing w u with
  | nil =>
    have e : u = (1,[]) := List.mem_singleton.mp h
    simp [e]
  | cons i m ih =>
    obtain ⟨t,ht,a,ha,rfl⟩ := combine_mem (sign i w) h
    obtain ⟨p,nod,_⟩ := mode_kept i w ha
    obtain ⟨q,tail⟩ := ih _ ht
    have first : ∀ s ∈ a.2, s ∈ w ∧ s.1 = i :=
      fun s hs => (here_iff i w s).mp (p.sublist.subset hs)
    have last : ∀ s ∈ t.2, s ∈ w ∧ s.1 ≠ i :=
      fun s hs => (away_iff i w s).mp (q hs)
    change a.2 ++ t.2 ⊆ w ∧ (a.2 ++ t.2).Nodup
    refine ⟨fun s hs => (List.mem_append.mp hs).elim (fun e => (first s e).1)
      (fun e => (last s e).1),List.nodup_append.mpr ⟨nod,tail,?_⟩⟩
    intro s hs r hr e
    subst r
    exact (last s hr).2 (first s hs).2

def coversModes (m : List F) (w : List (F × Bool)) := ∀ t ∈ w, t.1 ∈ m

omit [DecidableEq F] in
theorem no_modes {w : List (F × Bool)} (p : coversModes [] w) : w = [] := by
  cases w with
  | nil => rfl
  | cons t v => exact (List.not_mem_nil (p t List.mem_cons_self)).elim

theorem covers_away {i : F} {m : List F} {w : List (F × Bool)} (h : coversModes (i::m) w) :
    coversModes m (away i w) := by
  intro t ht
  obtain ⟨e,n⟩ := (away_iff i w t).mp ht
  exact (List.mem_cons.mp (h t e)).resolve_left n

theorem exact_modes (w : List (F × Bool)) : coversModes (w.map Prod.fst).dedup w :=
  fun _ ht => List.mem_dedup.mpr (List.mem_map_of_mem ht)

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.reduceModes
#print axioms XuGap.CanonicalBlocks.reduce
#print axioms XuGap.CanonicalBlocks.retained
#print axioms XuGap.CanonicalBlocks.coversModes
#print axioms XuGap.CanonicalBlocks.no_modes
#print axioms XuGap.CanonicalBlocks.covers_away
#print axioms XuGap.CanonicalBlocks.exact_modes
