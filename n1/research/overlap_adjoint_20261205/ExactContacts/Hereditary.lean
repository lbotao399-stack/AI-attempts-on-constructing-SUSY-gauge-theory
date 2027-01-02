import ExactContacts.Retained
import ExactContacts.ChooseMap

/-! # Both changes of order preserve the retained subspace -/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeCharacter SectorGap.LocalOrder
namespace ExactContacts

theorem pieces_retained {l : List Factor} (h : retained l) : Wick.pieces l ≤ retainedSpace := by
  refine Submodule.span_mono ?_
  rintro _ ⟨k,s,rfl⟩
  exact ⟨k,retained_sublist h s,rfl⟩

theorem retain_scale {a : ℝ} (ha : 0 < a) (s : ℝ) {P : Raw} (h : P ∈ retainedSpace) :
    Wick.scaleBy a s P ∈ retainedSpace := by
  unfold retainedSpace at h
  induction h using Submodule.span_induction with
  | mem Q t =>
    obtain ⟨l,b,rfl⟩ := t
    rw [Wick.scaleBy_word ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,b,rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ u v => rw [map_add]; exact add_mem u v
  | smul c P _ u => rw [map_smul]; exact Submodule.smul_mem _ _ u

theorem retain_correct {P : Raw} (h : P ∈ retainedSpace) : Wick.correct P ∈ retainedSpace := by
  unfold retainedSpace at h
  induction h using Submodule.span_induction with
  | mem Q t =>
    obtain ⟨l,b,rfl⟩ := t
    rw [Wick.correct_word]
    exact pieces_retained b (Wick.pieces_build l)
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ u v => rw [map_add]; exact add_mem u v
  | smul c P _ u => rw [map_smul]; exact Submodule.smul_mem _ _ u

theorem retain_clean {P : Raw} (h : P ∈ retainedSpace) : Wick.clean P ∈ retainedSpace := by
  have o : (1 : Raw) ∈ retainedSpace := Submodule.subset_span ⟨[],List.Pairwise.nil,word_nil.symm⟩
  rw [Wick.clean_apply]
  exact sub_mem h (Submodule.smul_mem _ _ o)

theorem retain_phase {P : Raw} (h : P ∈ retainedSpace) : rawQuarter P ∈ retainedSpace := by
  rw [← choose_iff,choose_chiral,choose_fixed h]

theorem retain_convert {a : ℝ} (ha : 0 < a) {P : Raw} (h : P ∈ retainedSpace) :
    Wick.convertAt a P ∈ retainedSpace := by
  rw [Wick.convert_apply]
  exact retain_scale ha _ (retain_clean (retain_correct (retain_scale ha _ h)))

theorem retain_plain {a : ℝ} (ha : 0 < a) {P : Raw} (h : P ∈ retainedSpace) :
    plainAt a P ∈ retainedSpace := by
  rw [plain_quarter]
  exact retain_phase (retain_convert ha (retain_phase (retain_phase (retain_phase h))))

variable {tr : Trajectory} {R : Renormalization tr}

theorem choose_transform (h : chosen R = R) : chosen (Wick.transform R) = Wick.transform R := by
  refine (chosen_fixed _).mpr fun i N V γ => ?_
  rw [Wick.coefficients]
  exact retain_convert (tr.a_pos N) ((chosen_fixed _).mp h i N V γ)

theorem choose_ordinary (h : chosen R = R) : chosen (ordinary R) = ordinary R := by
  refine (chosen_fixed _).mpr fun i N V γ => ?_
  rw [ordinary_row]
  exact retain_plain (tr.a_pos N) ((chosen_fixed _).mp h i N V γ)

theorem transform_iff (R : Renormalization tr) :
    chosen (Wick.transform R) = Wick.transform R ↔ chosen R = R :=
  ⟨fun h => by simpa only [ordinary_transform] using choose_ordinary h,choose_transform⟩

theorem ordinary_iff (R : Renormalization tr) :
    chosen (ordinary R) = ordinary R ↔ chosen R = R :=
  ⟨fun h => by simpa only [transform_ordinary] using choose_transform h,choose_ordinary⟩

end ExactContacts
