import StripBound.Matrix

/-! Move the test and both outer states by the same spatial vector. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
open MeasureTheory Function
variable {ι : Type*} {I : Finset ι} {y₀ : ι → Test} {c₀ : ι → ℂ}
variable {F K : Packet}
theorem move_join (y : E4) (u v : Word) :
    move y (u ++ v) = move y u ++ move y v :=
  List.map_append

theorem move_cons (y : E4) (p : Mark) (u : Word) :
    move y (p :: u) = shiftM y p :: move y u := rfl

theorem move_move (x y : E4) (u : Word) :
    move x (move y u) = move (x+y) u := by
  rw [move,move,move,List.map_map]
  refine List.map_congr_left (fun p _ => Prod.ext rfl ?_)
  ext z
  change p.2 (z-x-y) = p.2 (z-(x+y))
  rw [sub_sub]

theorem move_slide (y : E4) (t : ℝ) (w : Word) :
    move y (slide 0 t w) = slide 0 t (move y w) := by
  change move y (move (axis 0 t) w) = move _ (move y w)
  rw [move_move,move_move,add_comm]

theorem move_bra (o : Ops) (hy : y 0 = 0) (w : Word) : move y (bra o w) = bra o (move y w) := by
  have z : BoundsSplit.flip 0 y = y := by
    ext j
    rw [flip_apply]
    split
    · next e => subst j;rw [hy,neg_zero]
    rfl
  simp only [move,bra,reflW,List.map_reverse,List.map_map]
  apply congrArg List.reverse
  refine List.map_congr_left (fun p _ => Prod.ext rfl ?_)
  ext x
  change conj (p.2 (BoundsSplit.flip 0 (x-y))) = conj (p.2 (BoundsSplit.flip 0 x-y))
  rw [map_sub,z]

def Packet.across (F : Packet) (hy : y 0 = 0) : Packet :=
  ⟨F.n,F.weight,fun j => move y (F.words j),fun j => move_positive (F.pos j) hy.ge⟩

theorem square_move (q : Laws S G o) (hy : y 0 = 0) (F : Packet) :
    square S o (F.across hy) = square S o F := by
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := common_shift q.pts q.trans (bridge_order (F.pos i) (F.pos j) o) y
  rw [move_join,move_bra o hy] at h
  exact congrArg (conj (F.weight i) * F.weight j * ·) h

theorem through_move (q : Laws S G o) (hy : y 0 = 0) (a : Near ε f)
    (V : Label) (F K : Packet) :
    through S o (F.across hy) (K.across hy) ε (V,shiftT y f) = through S o F K ε (V,f) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := common_shift q.pts q.trans (a.ordered V (F.pos i) (K.pos j) o) y
  rw [move_join,move_bra o hy,move_cons,move_slide,move_slide] at h
  exact congrArg (conj (F.weight i) * K.weight j * ·) h

#print axioms StripBound.move_join
#print axioms StripBound.move_cons
#print axioms StripBound.move_move
#print axioms StripBound.move_slide
#print axioms StripBound.move_bra
#print axioms StripBound.Packet.across
#print axioms StripBound.square_move
#print axioms StripBound.through_move

end StripBound
end
