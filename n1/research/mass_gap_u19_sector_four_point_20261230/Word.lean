import LatticeGap.Root

/-! Reflected lists on the actual common space of labels. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}

abbrev Block (T : Theory) := List (T.L × Test)

def bounded (l : Block T) : Prop := ∀ p ∈ l, HasCompactSupport p.2

def vector (T : Theory) (l : Block T) (v : T.U.smooth) : T.U.smooth :=
  (l.map fun p => T.field p.1 p.2).prod v

def bar (g : Test) : Test :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) g

def flip (T : Theory) (p : T.L × Test) : T.L × Test := (T.star p.1, bar p.2)

def dagger (T : Theory) (l : Block T) : Block T := (l.map (flip T)).reverse

def square (T : Theory) (l : Block T) : Block T := dagger T l ++ l

theorem bounded.flip {l : Block T} (h : bounded l) : bounded (T := T) (dagger T l) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
  exact (h x hx).comp_left (g := fun z : ℂ => conj z) (map_zero _)

theorem bounded.square {l : Block T} (h : bounded l) : bounded (T := T) (square T l) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (h.flip p) (h p)

theorem cons (T : Theory) (p : T.L × Test) (l : Block T) (v : T.U.smooth) :
    vector T (p :: l) v = T.field p.1 p.2 (vector T l v) := rfl

theorem app (T : Theory) (l r : Block T) (v : T.U.smooth) :
    vector T (l ++ r) v = vector T l (vector T r v) := by
  simp only [vector, List.map_append, List.prod_append, Module.End.mul_apply]

#print axioms SectorFourth.Block
#print axioms SectorFourth.bounded
#print axioms SectorFourth.vector
#print axioms SectorFourth.bar
#print axioms SectorFourth.flip
#print axioms SectorFourth.dagger
#print axioms SectorFourth.square
#print axioms SectorFourth.bounded.flip
#print axioms SectorFourth.bounded.square
#print axioms SectorFourth.cons
#print axioms SectorFourth.app

end SectorFourth
end
