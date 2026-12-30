import SeamChoice

/-! Explicit cuts for the seven exceptional period labels. The first
component selects a smaller block. The other two components are distinct
directions in its complement. -/
set_option autoImplicit false
set_option maxRecDepth 10000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Transport Actual1655.Spectral
namespace Actual1655.EvenFlux

/-- Use the bits 01, 02 and 03. In the three balanced cases exclude axis
zero from the chosen block. The value for 000 is never used by an
exceptional label. -/
def cutData (l : Label) : Finset Axis × Axis × Axis :=
  match l.1, l.2.1, l.2.2.1 with
  | true, true, true => ({0},1,2)
  | true, true, false => ({1,2},0,3)
  | true, false, true => ({1,3},0,2)
  | true, false, false => ({1},0,2)
  | false, true, true => ({2,3},0,1)
  | false, true, false => ({2},0,1)
  | false, false, true => ({3},0,1)
  | false, false, false => (∅,0,1)

def cutForm (L : Finset Axis) (i j : Axis) : Bool :=
  (!(decide (i ∈ L)) && decide (j ∈ L)) ^^ (decide (i ∈ L) && !(decide (j ∈ L)))

set_option maxHeartbeats 2400000 in
theorem cut_data_valid (l : Label) (exc : exceptional l = true) :
    let (L,a,b) := cutData l
    (L.card = 1 ∨ L.card = 2) ∧ a ∉ L ∧ b ∉ L ∧ a ≠ b ∧
      ∀ i j, form l i j = cutForm L i j := by
  suffices h : ∀ a b c d e f : Bool, let t : Label := (a,b,c,d,e,f)
      exceptional t = true →
        let (L,u,v) := cutData t
        (L.card = 1 ∨ L.card = 2) ∧ u ∉ L ∧ v ∉ L ∧ u ≠ v ∧
          ∀ i j, form t i j = cutForm L i j by
    exact h l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 exc
  decide +kernel

theorem cut_assignment (l : Label) (exc : exceptional l = true) :
    ∃ (L : Finset Axis) (a b : Axis), (L.card = 1 ∨ L.card = 2) ∧
      a ∉ L ∧ b ∉ L ∧ a ≠ b ∧ form l = (fun i j =>
        ((!(decide (i ∈ L)) && decide (j ∈ L)) ^^
          (decide (i ∈ L) && !(decide (j ∈ L))))) := by
  have h := cut_data_valid l exc
  generalize cutData l = t at h
  obtain ⟨L,a,b⟩ := t
  obtain ⟨size,ha,hb,hne,hf⟩ := h
  exact ⟨L,a,b,size,ha,hb,hne,funext fun i => funext (hf i)⟩

theorem cut_faces (N : Side) (L : Finset Axis) :
    sheets (N:=N) (cutForm L) =
      faces (fun j => !(decide (j ∈ L))) (fun j => decide (j ∈ L)) := by
  funext x i j
  rfl

theorem cut_effective_x (L : Finset Axis) (i : Axis) :
    effective (fun j => !(decide (j ∈ L))) (fun j => decide (j ∈ L)) 0 i =
      decide (i ∈ L) := by
  change (!(!(decide (i ∈ L)))) = _
  exact Bool.not_not _

theorem cut_effective_y (L : Finset Axis) (i : Axis) :
    effective (fun j => !(decide (j ∈ L))) (fun j => decide (j ∈ L)) 1 i =
      !(decide (i ∈ L)) := by
  simp [effective,charBit]

theorem cut_effective_z (L : Finset Axis) (i : Axis) :
    effective (fun j => !(decide (j ∈ L))) (fun j => decide (j ∈ L)) 2 i = false := by
  change (!( (!(decide (i ∈ L))) ^^ decide (i ∈ L) )) = false
  cases decide (i ∈ L) <;> rfl

theorem cut_effective (L : Finset Axis) (size : L.card = 1 ∨ L.card = 2) :
    (∀ i, effective (fun j => !(decide (j ∈ L))) (fun j => decide (j ∈ L)) 2 i = false) ∧
    (∀ c, c ≠ 2 → ∃ i,
      effective (fun j => !(decide (j ∈ L))) (fun j => decide (j ∈ L)) c i = true) := by
  have hr : 0 < Lᶜ.card := by
    rw [Finset.card_compl]
    simp only [Axis,Fintype.card_fin]
    omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hr
  refine ⟨cut_effective_z L,?_⟩
  intro c hc
  fin_cases c
  · exact ⟨a,(cut_effective_x L a).trans (decide_eq_true ha)⟩
  · exact ⟨b,(cut_effective_y L b).trans (by simp [Finset.mem_compl.mp hb])⟩
  · exact (hc rfl).elim

/-- The same two masks determine the fundamental correction and the
effective characters. The two selected axes are in R, off the cut L. -/
theorem cut_model (N : Side) (l : Label) (exc : exceptional l = true) :
    ∃ (L : Finset Axis) (a b : Axis),
      let A := fun i => !(decide (i ∈ L))
      let B := fun i => decide (i ∈ L)
      (L.card = 1 ∨ L.card = 2) ∧ a ∉ L ∧ b ∉ L ∧ a ≠ b ∧
        sheets (N:=N) (form l) = faces A B ∧
        (∀ i, effective A B 2 i = false) ∧
        (∀ c, c ≠ 2 → ∃ i, effective A B c i = true) := by
  obtain ⟨L,a,b,sz,ha,hb,ne,formL⟩ := cut_assignment l exc
  refine ⟨L,a,b,sz,ha,hb,ne,?_,cut_effective L sz⟩
  rw [formL]
  exact cut_faces N L

#print axioms cut_data_valid
#print axioms cut_assignment
#print axioms cut_faces
#print axioms cut_effective_x
#print axioms cut_effective_y
#print axioms cut_effective_z
#print axioms cut_effective
#print axioms cut_model
end Actual1655.EvenFlux
