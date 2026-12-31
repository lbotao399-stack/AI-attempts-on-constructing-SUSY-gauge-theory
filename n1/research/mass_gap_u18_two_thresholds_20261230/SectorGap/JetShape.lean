import SectorGap.JetBest

/-!
# Shapes of words under a change of axes

The only information needed is the exact weight and the derivative
string on each gluino. Colors, spin components and curvature
directions may mix freely inside one shape.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry SectorGap.LocalOrder.Blocks
namespace SectorGap.LocalOrder.Jets

abbrev Axes := Equiv.Perm (Fin 4)
abbrev Mark := ℕ × Option Dirs

def derivatives : Letter → Option Dirs
  | .curv _ _ _ => none
  | .gluino ds _ => some ds

def mark (p : Factor) : Mark := (p.1.weight,derivatives p.1)

def rename (e : Axes) (p : Factor) : Mark :=
  (p.1.weight,(derivatives p.1).map (List.map e))

def compatibleMarks : Option Dirs → Option Dirs → Prop
  | some ds, some es => Common ds es
  | _, _ => True

def orderedMarks (l : List Mark) := l.Pairwise fun a b => compatibleMarks a.2 b.2

theorem admit_mark (p q : Factor) : compatibleMarks (mark p).2 (mark q).2 ↔ Wick.aligned p.1 q.1 := by
  rcases p with ⟨(_|_),_⟩ <;> rcases q with ⟨(_|_),_⟩ <;> exact Iff.rfl

theorem grouped_iff (l : List Factor) : orderedMarks (l.map mark) ↔ Wick.Grouped l := by
  simp only [orderedMarks,List.pairwise_map,admit_mark,Wick.Grouped]

theorem reversed {l : List Mark} (h : orderedMarks l) : orderedMarks l.reverse := by
  refine List.pairwise_reverse.mpr (List.Pairwise.imp ?_ h)
  rintro ⟨_,_|ds⟩ ⟨_,_|es⟩ d <;> try exact trivial
  obtain ⟨r,p,a,b⟩ := d
  exact ⟨r,p,b,a⟩

theorem permuted (e : Axes) {r : Dirs} (p : r.Perm axes) : (r.map e).Perm axes := by
  have a : ∀ i, axes.count i = 1 := by decide
  apply List.perm_iff_count.mpr
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [List.count_map_of_injective r e e.injective,p.count_eq,a,a]

theorem change_chain (e : Axes) (r d : Dirs) :
    (chain r (fun i => d.count i)).map e =
      chain (r.map e) (fun i => (d.map e).count i) := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    simp only [chain,List.flatMap_cons,List.map_append,List.map_replicate,List.map_cons,
      List.count_map_of_injective d e e.injective] at ih ⊢
    rw [ih]

theorem common_map (e : Axes) {d f : Dirs} (h : Common d f) : Common (d.map e) (f.map e) := by
  obtain ⟨r,p,a,b⟩ := h
  exact ⟨r.map e,permuted e p,(congrArg (List.map e) a).trans (change_chain e r d),
    (congrArg (List.map e) b).trans (change_chain e r f)⟩

theorem renamed (e : Axes) {l : List Factor} (h : Wick.Grouped l) :
    orderedMarks (l.map (rename e)) := by
  refine List.pairwise_map.mpr (List.Pairwise.imp ?_ h)
  rintro ⟨(_|_),_⟩ ⟨(_|_),_⟩ a <;> try exact trivial
  exact common_map e a

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.grouped_iff
#print axioms SectorGap.LocalOrder.Jets.reversed
#print axioms SectorGap.LocalOrder.Jets.common_map
#print axioms SectorGap.LocalOrder.Jets.renamed
