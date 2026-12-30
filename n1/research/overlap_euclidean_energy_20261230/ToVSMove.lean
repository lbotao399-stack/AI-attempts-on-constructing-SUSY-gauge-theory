import ToVEnd

/-! The translation orbit of a countable family of compact words has separable span. -/
noncomputable section
open Set TopologicalSpace
open GoT GoT.Theory SpacetimeMixing
namespace EuclideanTotal
variable {T : Theory} {s : Set T.L} {d : Set Test}

def ket (T : Theory) (s : Set T.L) (d : Set Test) (p : List (s × d)) : T.U.smooth :=
  word T (p.map fun z => (z.1.val,z.2.val)) T.Ω

def moving (T : Theory) (s : Set T.L) (d : Set Test) : Submodule ℂ T.U.smooth :=
  Submodule.span ℂ {v | ∃ (p : List (s × d)) (x : E4), v = T.U.move x (ket T s d p)}

def hull (T : Theory) (s : Set T.L) (d : Set Test) : Submodule ℂ T.H :=
  ((moving T s d).map T.U.smooth.subtype).topologicalClosure

theorem gen (p : List (s × d)) (x : E4) : T.U.trans x (ket T s d p) ∈ hull T s d := by
  apply Submodule.le_topologicalClosure
  exact ⟨T.U.move x (ket T s d p), Submodule.subset_span ⟨p,x,rfl⟩,rfl⟩

theorem stable_moving (T : Theory) (s : Set T.L) (d : Set Test) :
    LocalCore.Stable T.U (moving T s d) := by
  intro v hv x
  change T.U.move x v ∈ moving T s d
  unfold moving at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨p,y,rfl⟩ := hv
    exact Submodule.subset_span ⟨p,x+y,Subtype.ext (T.U.trans_add x y _).symm⟩
  | zero =>
    have e : T.U.move x 0 = 0 := Subtype.ext (map_zero (T.U.trans x))
    exact e.symm ▸ (moving T s d).zero_mem
  | add x y _ _ i j =>
    rw [Move.move_add]
    exact (moving T s d).add_mem i j
  | smul a x _ i =>
    rw [Move.move_smul]
    exact (moving T s d).smul_mem a i

theorem small_hull (hs : s.Countable) (hd : d.Countable)
    (all : ∀ y : T.H, y ∈ hull T s d) : SeparableSpace T.H := by
  letI := hs.to_subtype
  letI := hd.to_subtype
  let R := ⋃ p : List (s × d), Set.range fun x : E4 => T.U.trans x (ket T s d p)
  have count : IsSeparable R :=
    IsSeparable.iUnion fun p => isSeparable_range (T.U.trans_continuous (ket T s d p))
  have inc : (moving T s d).map T.U.smooth.subtype ≤ Submodule.span ℂ R := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨p,x,rfl⟩
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨p,x,rfl⟩)
  have dense : Dense (Submodule.span ℂ R : Set T.H) :=
    fun y => closure_mono (show ((moving T s d).map T.U.smooth.subtype : Set T.H) ⊆
      (Submodule.span ℂ R : Set T.H) from inc) (all y)
  exact dense.isSeparable_iff.mp count.span

#print axioms EuclideanTotal.ket
#print axioms EuclideanTotal.moving
#print axioms EuclideanTotal.hull
#print axioms EuclideanTotal.gen
#print axioms EuclideanTotal.stable_moving
#print axioms EuclideanTotal.small_hull
end EuclideanTotal
