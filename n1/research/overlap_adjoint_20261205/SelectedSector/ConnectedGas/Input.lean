import ConnectedGas.Fibers
import ConnectedGas.Observe
import ConnectedGas.Powers

/-! Relate the physical numbering to an arbitrary signed exterior input list. Repeated keys vanish inside this common side of the physical table. -/
namespace XuGap.ConnectedGas
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths PhysicalKeys GroupedPaths ActualExteriorCoefficientRead851
variable {Ω Y I : Type} {N n : ℕ} {α s q h : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    {d : I → ℕ} (key : ∀ i, Fin (d i) ↪ Fin N)
open ActualWickTablePolynomial851
variable [Fintype Y] [LinearOrder Y] {B : ℝ}
    (ha : 0 ≤ α) (hh : 0 < h) (hs : 0 ≤ s)
    (o : A.cap s) (p : C.cap B) (sq : squareRows C.price q)

variable {S : Type} [DecidableEq S] (slot : S → Fin N) (seqs : I → List S)
    (same : ∀ i, (seqs i).map slot = (List.finRange (d i)).map (key i))
    (x : Ω) (y : Finset Y)
    (skew : ∀ i j, C.read x (slot i) (slot j) + C.read x (slot j) (slot i) = 0)

omit [DecidableEq S] in
include same in
theorem concatenate_input (u : Fin n → I) :
    incoming u key = (sequenceOf seqs u).map slot := by
  have e : List.ofFn u = (List.finRange n).map u := by
    rw [List.finRange,List.map_ofFn]; rfl
  rw [incoming,positions,List.map_flatMap,sequenceOf,e,List.map_flatMap,List.flatMap_map]
  simp only [List.map_map,Function.comp_def,same]
  rfl

omit [DecidableEq S] in
include same skew in
theorem input_zero (u : Fin n → I) (bad : ¬ (incoming u key).Nodup) :
    original A C key u x y = 0 := by
  refine repeated_zero A C key u x y ?_ bad
  intro i hi j hj
  rw [concatenate_input key slot seqs same] at hi hj
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hj
  exact skew v w

include same in
theorem input_read (u : Fin n → I) :
    original A C key u x y =
      observe slot (C.read x) skew (A.read x) [] [] y (wedge (sequenceOf seqs u)) := by
  rw [observe_empty,original,concatenate_input key slot seqs same]

end
end XuGap.ConnectedGas
#print axioms XuGap.ConnectedGas.concatenate_input
#print axioms XuGap.ConnectedGas.input_zero
#print axioms XuGap.ConnectedGas.input_read
