import YM.Lattice.Faces
import Mathlib.Tactic

/-! Actual four stored positive reads for the original sorted
positive Face/square. A fixed stored raw bond occurs in at most six
physical labeled faces, uniformly including periodic wraps. -/
noncomputable section
set_option autoImplicit false
namespace YM.Lattice

def actualAuthorRawFaceEdges432 {n : Side} (p : Face (Per n)) :
    List (Edge (Site n)) :=
  [(p.1,p.2.val.1),
   (p.1+step p.2.val.1,p.2.val.2),
   (p.1+step p.2.val.2,p.2.val.1),
   (p.1,p.2.val.2)]

/-- Literal actual positive square, including its two inverse
predecessor reads. -/
theorem actualAuthorRawFaceValue432 {n : Side} {K : Type*} [Group K]
    (U : Links (Per n) K) (p : Face (Per n)) :
    faceValue U p =
      U (p.1,p.2.val.1) *
        (U (p.1+step p.2.val.1,p.2.val.2) *
          ((U (p.1+step p.2.val.2,p.2.val.1))⁻¹ *
            (U (p.1,p.2.val.2))⁻¹)) := by
  rcases p with ⟨x,⟨⟨i,j⟩,hij⟩⟩
  unfold faceValue square
  simp only [travel,Step.pos_read,Step.neg_read,posDir,negDir,Step.vec,
    Bool.false_eq_true,if_false,if_true,mul_one]
  rw [show x+step i+step j-step i=x+step j by abel,
    show x+step i+step j + -step i-step j=x by abel]

def actualAuthorIncidentFace432 {n : Side} (e : Edge (Site n))
    (j : {j : Axis // j≠e.2} × Bool) : Face (Per n) :=
  (if j.2 then e.1-step j.1.val else e.1,
    PlaqAxes.ordered e.2 j.1.val (Ne.symm j.1.property))

theorem actualAuthorIncidentFaceCover432 {n : Side} (e : Edge (Site n))
    (p : Face (Per n)) (h : e∈actualAuthorRawFaceEdges432 p) :
    ∃ j : {j : Axis // j≠e.2} × Bool,actualAuthorIncidentFace432 e j=p := by
  rcases p with ⟨x,⟨⟨i,j⟩,hij⟩⟩
  change i<j at hij
  simp only [actualAuthorRawFaceEdges432,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · refine ⟨(⟨j,Ne.symm hij.ne⟩,false),?_⟩
    simp [actualAuthorIncidentFace432,PlaqAxes.ordered,min_eq_left hij.le,max_eq_right hij.le]
  · refine ⟨(⟨i,hij.ne⟩,true),?_⟩
    simp [actualAuthorIncidentFace432,PlaqAxes.ordered,min_eq_right hij.le,max_eq_left hij.le]
  · refine ⟨(⟨j,Ne.symm hij.ne⟩,true),?_⟩
    simp [actualAuthorIncidentFace432,PlaqAxes.ordered,min_eq_left hij.le,max_eq_right hij.le]
  · refine ⟨(⟨i,hij.ne⟩,false),?_⟩
    simp [actualAuthorIncidentFace432,PlaqAxes.ordered,min_eq_right hij.le,max_eq_left hij.le]

theorem actualAuthorIncidentOtherAxisCard432 (i : Axis) :
    Fintype.card {j : Axis // j≠i} = 3 := by
  fin_cases i <;> decide

theorem actualAuthorRawEdgeIncidentFaceCard432 {n : Side} (e : Edge (Site n)) :
    (Finset.univ.filter fun p : Face (Per n) => e∈actualAuthorRawFaceEdges432 p).card≤6 := by
  classical
  have hsub :
      Finset.univ.filter (fun p : Face (Per n) => e∈actualAuthorRawFaceEdges432 p) ⊆
        Finset.univ.image (actualAuthorIncidentFace432 e) := by
    intro p hp
    obtain ⟨j,hj⟩ := actualAuthorIncidentFaceCover432 e p (Finset.mem_filter.mp hp).2
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  apply (Finset.card_le_card hsub).trans (Finset.card_image_le.trans _)
  rw [Finset.card_univ,Fintype.card_prod,actualAuthorIncidentOtherAxisCard432]
  decide

end YM.Lattice
#print axioms YM.Lattice.actualAuthorRawEdgeIncidentFaceCard432
