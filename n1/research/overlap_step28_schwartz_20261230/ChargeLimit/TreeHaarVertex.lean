import ChargeLimit.TreeHaarWalk

/-! Parameterization of the full anchored gauge group by its fifteen free vertices per cell. -/
noncomputable section
open Paper MeasureTheory Set
open scoped Topology Classical
namespace ChargeLimit.TreeHaar
open Whitney (Bit root node lo hi)
open Forest (Anchored Fixed Branch lift reduce top)
open Haar (Edge Links law)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {b : Bit}
variable {U W : GaugeField (N*2)} {V : GaugeField N}

variable {t : Paper.Lattice (N*2) → SU2}

def vertex (t : Paper.Lattice (N*2) → SU2) : Links (Child N) := fun p => t (site p)

def extend (G : Links (Child N)) (y : Paper.Lattice (N*2)) :=
  let p := (Whitney.cells N).symm y
  if h : p.2 = root then (1:SU2) else G (p.1,⟨p.2,h⟩)

lemma extend_node (G : Links (Child N)) (x : Lattice N) (b : Bit) :
    extend G (node x b) = if h : b = root then 1 else G (x,⟨b,h⟩) := by
  rw [extend,← Whitney.cells_apply,Equiv.symm_apply_apply]

lemma anchored (G : Links (Child N)) : Anchored (extend G) := by
  intro x
  rw [← Whitney.at_root,extend_node,dif_pos rfl]

lemma vertex_extend (G : Links (Child N)) : vertex (extend G) = G := by
  funext p
  rw [vertex,site,extend_node,dif_neg p.2.property]

lemma extend_vertex (h : Anchored t) : extend (vertex t) = t := by
  funext y
  obtain ⟨⟨x,b⟩,rfl⟩ := (Whitney.cells N).surjective y
  rw [Whitney.cells_apply,extend_node]
  split
  · rename_i he
    rw [he,Whitney.at_root,h]
  rfl

lemma extend_cont (N : ℕ+) : Continuous (extend (N:=N)) := by
  refine continuous_pi fun y => ?_
  obtain ⟨⟨x,b⟩,rfl⟩ := (Whitney.cells N).surjective y
  by_cases h : b = root
  · simp only [Whitney.cells_apply,extend_node,dif_pos h]
    exact continuous_const
  simp only [Whitney.cells_apply,extend_node,dif_neg h]
  exact continuous_apply _

def frame (U : GaugeField (N*2)) : Links (Child N) := vertex (lift U)

lemma frame_cont (N : ℕ+) : Continuous (frame (N:=N)) :=
  continuous_pi fun p => (continuous_apply (site p)).comp (lift_cont N)

lemma frame_fixed (h : Fixed U) : frame U = 1 := by
  rw [frame,h.lift_one]
  rfl

end ChargeLimit.TreeHaar
