import XuGap.ProjectedClosed

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Borel topology of the full zero projection across rank changes
-/

variable {I : Type} [Fintype I] [DecidableEq I]

def projectionSystem (A P B : Entries I) : Prop :=
  blockOf P * blockOf P = blockOf P ∧
  blockOf P * blockOf A = 0 ∧ blockOf A * blockOf P = 0 ∧
  1 - blockOf P = blockOf A * blockOf B ∧
  blockOf A * blockOf B = blockOf B * blockOf A

theorem projection_system_iff (A P : Entries I) :
    (∃ B, projectionSystem A P B) ↔ ZeroProjection (blockOf A) (blockOf P) := by
  constructor
  · rintro ⟨B,s,l,r,g,h⟩
    exact ⟨s,l,r,blockOf B,g,h⟩
  · rintro ⟨s,l,r,B,g,h⟩
    exact ⟨entriesOf B,s,l,r,g,h⟩

theorem projection_closed {C : Set (Entries I)} (hc : IsClosed C) :
    IsClosed {z : Entries I × Entries I × Entries I |
      z.2.1 ∈ C ∧ projectionSystem z.1 z.2.1 z.2.2} := by
  let T := Entries I × Entries I × Entries I
  have a : Continuous (fun z : T => blockOf z.1) := continuous_block.comp continuous_fst
  have p : Continuous (fun z : T => blockOf z.2.1) := continuous_block.comp continuous_snd.fst
  have b : Continuous (fun z : T => blockOf z.2.2) := continuous_block.comp continuous_snd.snd
  exact (hc.preimage continuous_snd.fst).inter
    ((isClosed_eq (p.mul p) p).inter ((isClosed_eq (p.mul a) continuous_const).inter
      ((isClosed_eq (a.mul p) continuous_const).inter
        ((isClosed_eq (continuous_const.sub p) (a.mul b)).inter
          (isClosed_eq (a.mul b) (b.mul a))))))

theorem projection_witness {C : Set (Entries I)} (hc : IsClosed C) :
    MeasurableSet {A : Entries I | ∃ P ∈ C, ZeroProjection (blockOf A) (blockOf P)} := by
  simp only [← projection_system_iff]
  have e : {A : Entries I | ∃ P ∈ C, ∃ B, projectionSystem A P B} =
      {A : Entries I | ∃ z : Entries I × Entries I, z.1 ∈ C ∧ projectionSystem A z.1 z.2} := by
    apply Set.ext
    intro A
    exact ⟨fun ⟨P,p,B,b⟩ => ⟨(P,B),p,b⟩,fun ⟨⟨P,B⟩,p,b⟩ => ⟨P,p,B,b⟩⟩
  rw [e]
  exact closed_witness (P := fun (A : Entries I) (z : Entries I × Entries I) => z.1 ∈ C ∧ projectionSystem A z.1 z.2)
    (projection_closed hc)

open Classical in
def zeroSelector (A : Entries I) : Entries I :=
  if h : ∃ P, ZeroProjection (blockOf A) P then entriesOf h.choose else 0

theorem selected_projection {A : Entries I} {P : Matrix I I ℂ}
    (h : ZeroProjection (blockOf A) P) : zeroSelector A = entriesOf P := by
  have d := Exists.intro P h
  rw [zeroSelector,dif_pos d,zero_unique d.choose_spec h]

theorem measurable_projector : Measurable (zeroSelector (I := I)) := by
  apply measurable_of_isClosed
  intro C hc
  let S : Set (Entries I) := {A | ∃ P, ZeroProjection (blockOf A) P}
  have m : MeasurableSet S := by
    simpa only [S,Set.mem_univ,true_and,blockOf] using
      projection_witness (I := I) isClosed_univ
  have e : zeroSelector ⁻¹' C =
      {A : Entries I | ∃ P ∈ C, ZeroProjection (blockOf A) (blockOf P)} ∪
        (Sᶜ ∩ { _A : Entries I | (0 : Entries I) ∈ C }) := by
    apply Set.ext
    intro A
    by_cases h : ∃ P, ZeroProjection (blockOf A) P
    · obtain ⟨P,hp⟩ := h
      have d : A ∈ S := ⟨P,hp⟩
      simp only [Set.mem_preimage,selected_projection hp,Set.mem_union,Set.mem_setOf_eq,
        Set.mem_inter_iff,Set.mem_compl_iff,d,not_true_eq_false,false_and,or_false]
      exact ⟨fun k => ⟨entriesOf P,k,hp⟩,fun ⟨Q,k,hq⟩ => by
        rw [zero_unique hp hq,entries_retract]
        exact k⟩
    · have d : A ∉ S := h
      have t : ¬∃ P ∈ C, ZeroProjection (blockOf A) (blockOf P) :=
        fun ⟨P,_,p⟩ => h ⟨_,p⟩
      simp only [Set.mem_preimage,zeroSelector,dif_neg h,Set.mem_union,Set.mem_setOf_eq,
        Set.mem_inter_iff,Set.mem_compl_iff,d,t,not_false_eq_true,true_and,false_or]
  rw [e]
  exact (projection_witness hc).union (m.compl.inter (MeasurableSet.const _))

#print axioms XuGap.OriginalMeasure.Occupied.projection_system_iff
#print axioms XuGap.OriginalMeasure.Occupied.projection_closed
#print axioms XuGap.OriginalMeasure.Occupied.projection_witness
#print axioms XuGap.OriginalMeasure.Occupied.selected_projection
#print axioms XuGap.OriginalMeasure.Occupied.measurable_projector

end XuGap.OriginalMeasure.Occupied
