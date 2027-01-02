import SelectedSector.EmptyBand
import SelectedSector.CommonMotion
import SelectedSector.Odd
import XuGap.ActualCommonRNGeneratedOddWitness

/-! An odd state is detected by a literal odd compact word of
the given dense roster. The converse yields an original odd point block. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H K W L Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [MeasurableSpace Λ] {S : JointSpectrum H} {T : JointSpectrum K}
    {F : ContinuumFields S.resolution (Bool × W)}
    {G : ContinuumFields T.resolution (Bool × W)} {C : Common S F Λ}

omit [AddCommGroup W] [Module ℂ W] in
theorem transport_parity (hp : G.parity = F.parity) (l : List (ActualGroundAtom F)) :
    G.grade.sign (value G l) = if actualGroundWordParity l then -value G l else value G l := by
  have he : actualGroundWordParity (l.map (atom G)) = actualGroundWordParity l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons,actualGroundWordParity,ih,ActualGroundAtom.par,hp,atom]
  rw [value_act,← he]
  exact actualGroundAtomWord_grade _ G.vacuum G.evenVacuum

omit [AddCommGroup W] [Module ℂ W] in
theorem odd_index (C : Common S F Λ) (hp : G.parity = F.parity)
    (hd : Dense (↑(Submodule.span ℂ (range (fun i => value G (C.r i)))) : Set K))
    (ho : ∃ v : T.resolution.smooth, v ≠ 0 ∧ G.grade.core v = -v) :
    ∃ i, actualGroundWordParity (C.r i) = true ∧ value G (C.r i) ≠ 0 := by
  by_contra! hz
  have h : G.grade.sign = 1 := by
    apply dense_read hd
    intro i
    rw [transport_parity hp,ContinuousLinearMap.one_apply]
    split
    · rename_i hi
      rw [hz i hi,neg_zero]
    · rfl
  obtain ⟨v,hn,hg⟩ := ho
  have he : G.grade.sign (v:K) = -(v:K) := congrArg Subtype.val hg
  rw [h,ContinuousLinearMap.one_apply,eq_neg_iff_add_eq_zero,←two_smul ℂ,smul_eq_zero] at he
  exact hn (Subtype.ext (he.resolve_left two_ne_zero))

variable {U : Raw T W L}

theorem Raw.odd_iff (e : Eligible C T U.fields) (hp : U.fields.parity = F.parity) :
    U.odd ↔ ∃ i, actualGroundWordParity (C.r i) = true ∧ value U.fields (C.r i) ≠ 0 := by
  constructor
  · intro o
    obtain ⟨i,f,v,hi,_,hv⟩ := (U.bare o).oddSmear
    exact odd_index C hp e.dense (actualOriginalOddState U.fields hi f v hv)
  rintro ⟨i,hi,hn⟩
  have hd := actualOriginalWordCountable_dense U.fields (fun n => words U.fields (C.r n)) e.dense
  have hg := transport_parity hp (C.r i)
  rw [if_pos hi] at hg
  obtain ⟨j,f,v,hj,hf,hv⟩ := actualRNGeneratedOddWitness U.fields hd ⟨_,hn,hg⟩
  obtain ⟨x,u,hu⟩ := actualOriginalNonzeroPoint_ofSmear U.fields j f hf v hv
  obtain ⟨a,b,hb⟩ := band_witness _ x u v hu
  exact ⟨j,x,a,b,hj,hb⟩

#print axioms XuGap.SelectedSector.transport_parity
#print axioms XuGap.SelectedSector.odd_index
#print axioms XuGap.SelectedSector.Raw.odd_iff
end XuGap.SelectedSector
