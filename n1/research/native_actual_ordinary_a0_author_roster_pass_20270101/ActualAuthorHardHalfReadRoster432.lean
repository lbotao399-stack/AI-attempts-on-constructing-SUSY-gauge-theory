import YM.CF.Cubes.Refine

/-! Actual original odd-node doubled retained-link roster. The two
stored raw half-edge addresses of every positive retained edge are
literal Cube.links reads; their full labeled map is injective even
when the coarse period is one. No new geometric chart or tag. -/
noncomputable section
set_option autoImplicit false
namespace YM.CF.Cube
open YM.Lattice Lat SU

def actualAuthorHardHalfEdge432 (N : Side) :
    (Edge (Site N) × Bool) → Edge (Site (More N)) :=
  fun e => (node e.1.1 + (if e.2 then step e.1.2 else 0),e.1.2)

theorem actualAuthorOddNodeInjective432 (N : Side) :
    Function.Injective (node (N:=N)) := by
  intro x y h
  unfold node at h
  have he := add_right_cancel h
  rw [Ratio.root_embed,Ratio.root_embed] at he
  exact (assembly N).embed_injective he

theorem actualAuthorOddNodeResidue432 (N : Side) (x : Site N) :
    (assembly N).residue (node x) = 1 := by
  unfold node
  rw [map_add,Ratio.root_embed,Ratio.residue_embed,zero_add]
  rw [show (1 : Site (More N)) = wrap (More N) (1 : Cover) from by
    funext i; simp [wrap] <;> norm_num,Ratio.residue_wrap]
  funext i
  simp [wrap]

theorem actualAuthorHardResidueStep432 (N : Side) (i : Axis) :
    (assembly N).residue (step i) = step i := by
  rw [←wrap_step (More N) i,Ratio.residue_wrap,wrap_step]

/-- At its own stored direction the first half is odd and the second
half even; the actual finite torus residue proves this at the seam. -/
theorem actualAuthorHardHalfOwnResidue432
    (N : Side) (e : Edge (Site N)) (b : Bool) :
    ((assembly N).residue (actualAuthorHardHalfEdge432 N (e,b)).1) e.2 =
      (if b then 0 else 1) := by
  rcases e with ⟨x,i⟩
  cases b
  · simp [actualAuthorHardHalfEdge432,actualAuthorOddNodeResidue432]
  · change ((assembly N).residue (node x+step i)) i = 0
    rw [map_add,actualAuthorOddNodeResidue432,actualAuthorHardResidueStep432]
    change ((1 : Site (assembly N).count) i) + (step i : Site (assembly N).count) i = 0
    rw [step_apply,if_pos rfl]
    change (1 : ZMod 2) + 1 = 0
    decide

theorem actualAuthorHardHalfEdgeInjective432 (N : Side) :
    Function.Injective (actualAuthorHardHalfEdge432 N) := by
  rintro ⟨⟨x,i⟩,a⟩ ⟨⟨y,j⟩,b⟩ h
  have hij : i = j := congrArg Prod.snd h
  subst j
  have hr := congrArg (fun q : Edge (Site (More N)) =>
    ((assembly N).residue q.1) i) h
  change ((assembly N).residue (actualAuthorHardHalfEdge432 N ((x,i),a)).1) i =
    ((assembly N).residue (actualAuthorHardHalfEdge432 N ((y,i),b)).1) i at hr
  rw [actualAuthorHardHalfOwnResidue432,actualAuthorHardHalfOwnResidue432] at hr
  have hab : a=b := by
    cases a <;> cases b
    · rfl
    · change (1 : ZMod 2)=0 at hr
      exact False.elim ((by decide : (1 : ZMod 2)≠0) hr)
    · change (0 : ZMod 2)=1 at hr
      exact False.elim ((by decide : (0 : ZMod 2)≠1) hr)
    · rfl
  subst b
  have hh := congrArg Prod.fst h
  change node x + (if a then step i else 0) =
    node y + (if a then step i else 0) at hh
  have hxy := actualAuthorOddNodeInjective432 N (add_right_cancel hh)
  subst y
  rfl

/-- This is the actual installed Cube.links function, not a replacement
by a newly chosen hard product. -/
theorem actualAuthorHardPairLinks432 (N : Side) {K : Type*} [Group K]
    (U : RLink (More N) K) (e : Edge (Site N)) :
    links U e =
      U (actualAuthorHardHalfEdge432 N (e,false)) *
        U (actualAuthorHardHalfEdge432 N (e,true)) := by
  rcases e with ⟨x,i⟩
  simp [links,actualAuthorHardHalfEdge432]

end YM.CF.Cube
#print axioms YM.CF.Cube.actualAuthorHardHalfEdgeInjective432
#print axioms YM.CF.Cube.actualAuthorHardPairLinks432
