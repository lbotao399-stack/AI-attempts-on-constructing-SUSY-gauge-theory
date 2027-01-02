import CanonicalBlocks.DisjointModes
import CanonicalBlocks.Price

/-! An exact product in the branch list, before any exterior estimate. Scalar and zero branches of a block remain in their original positions. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys

variable {F : Type} [DecidableEq F] (u v : List (F × Bool))

theorem split_modes (m n : List F) (h : coversModes m u)
    (disj : ∀ i ∈ m, ∀ y ∈ v, i ≠ y.1) :
    reduceModes (m++n) (u++v) = combine 1 (reduceModes m u) (reduceModes n v) := by
  induction m generalizing u with
  | nil =>
    rw [no_modes h,List.nil_append,List.nil_append,reduceModes,unit_combine]
  | cons i m ih =>
    obtain ⟨e,a,s⟩ := disjoint_extract i u v (disj i List.mem_cons_self)
    have l : bits i (u++v) = bits i u := by rw [bits,e]; rfl
    rw [List.cons_append,reduceModes,reduceModes,s,l,a,
      ih _ (covers_away h) (fun j hj => disj j (List.mem_cons_of_mem i hj)),combine_assoc]

theorem split_reduce (d : apart u v) :
    reduce (u++v) = combine 1 (reduce u) (reduce v) := by
  have e : (u.map Prod.fst).Disjoint (v.map Prod.fst) := by
    intro i hi hj
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hj
    exact d t ht y hy eq.symm
  rw [reduce,List.map_append,dedup_append e,split_modes _ _ _ _ (exact_modes u)]
  · rfl
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hi)
    exact d t ht

theorem mass_append (d : apart u v) (r : ℝ) :
    mass r (reduce (u++v)) = mass r (reduce u) * mass r (reduce v) := by
  rw [split_reduce u v d,mass_combine,norm_one,one_mul]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.split_modes
#print axioms XuGap.CanonicalBlocks.split_reduce
#print axioms XuGap.CanonicalBlocks.mass_append
