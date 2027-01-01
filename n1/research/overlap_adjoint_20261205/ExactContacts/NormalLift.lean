import ExactContacts.NormalSize
import WeightTurn.Lift

/-!
# A single linear representative of the full classical quotient

The quotient is graded by canonical weight. Taking the minimum
component by component annihilates the entire kernel, including
relations involving different raw words.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeCharacter Recon.Quarter
open SectorGap.LocalOrder SectorGap.LocalOrder.Jets
open WeightTurn (piece piece_word pick part at_rep)
namespace ExactContacts

theorem piece_level (k : ℕ) (P : Raw) : piece k P ∈ SectorGap.LocalOrder.Jets.level k := by
  induction P using by_words with
  | word l =>
    change piece k (word l) ∈ SectorGap.LocalOrder.Jets.level k
    rw [piece_word]
    split
    · next h => exact h ▸ word_level l
    exact zero_mem _
  | add P Q u v => rw [map_add]; exact add_mem u v
  | smul c P u => rw [map_smul]; exact Submodule.smul_mem _ _ u

theorem piece_on_level (k : ℕ) {m : ℕ} {P : Raw} (h : P ∈ SectorGap.LocalOrder.Jets.level m) :
    piece k P = if m = k then P else 0 := by
  unfold SectorGap.LocalOrder.Jets.level at h
  induction h using Submodule.span_induction with
  | mem Q t =>
    obtain ⟨l,rfl,rfl⟩ := t
    exact piece_word _ _
  | zero => simp
  | add U V _ _ a b => rw [map_add,a,b]; split <;> simp
  | smul c U _ a => rw [map_smul,a]; split <;> simp

theorem piece_normal (k : ℕ) (P : Raw) : piece k (normalRows P) = normalRows (piece k P) := by
  induction P using by_words with
  | word l =>
    change piece k (normalRows (word l)) = normalRows (piece k (word l))
    rw [piece_on_level k (slice_le _ (normal_word l).1.inside),piece_word]
    split <;> simp
  | add U V u v => rw [map_add,map_add,map_add,map_add,u,v]
  | smul c U u => rw [map_smul,map_smul,map_smul,map_smul,u]

theorem normal_kernel : classicalZero ≤ LinearMap.ker normalRows := by
  intro P h
  apply LinearMap.mem_ker.mpr
  apply WeightTurn.ext_coeff
  intro l
  have t := normal_zero (piece_level (wordWeight l) P) (WeightTurn.relation h _)
  rw [← piece_normal] at t
  have u := congrArg (coeffL l) t
  rwa [pick,if_pos rfl] at u

def sectionMap : Label →ₗ[ℂ] Raw :=
  (classicalZero.liftQ normalRows normal_kernel).comp labels.subtype

theorem section_at {V : Label} {P : Raw} (h : V.val = classicalZero.mkQ P) :
    sectionMap V = normalRows P := by
  change classicalZero.liftQ normalRows normal_kernel V.val = _
  rw [h]; rfl

theorem section_rep (V : Label) : classicalZero.mkQ (sectionMap V) = V.val := by
  obtain ⟨P,h⟩ := exists_raw V
  rw [section_at h,normal_class,← h]

theorem section_fields {n : ℕ} {V : Label} (h : V ∈ Label.dim n) :
    sectionMap V ∈ polyDim n ⊓ Wick.groupedSpace := by
  obtain ⟨P,p,e⟩ := h
  rw [section_at e.symm]
  exact normal_polynomial p

theorem section_lift : WeightTurn.Lift sectionMap := by
  refine ⟨section_rep,fun _ _ h => (section_fields h).1,?_,?_,?_⟩
  · intro d V
    obtain ⟨P,h⟩ := exists_raw V
    rw [section_at h,section_at (at_rep d h),piece_normal]
  · intro a V
    obtain ⟨P,h⟩ := exists_raw V
    rw [section_at h,section_at (lrefl_mk _ _ _ h)]
    exact normal_action (stable_refl a) P
  · intro V
    obtain ⟨P,h⟩ := exists_raw V
    rw [section_at h,section_at (lQuarter_mk _ _ h)]
    exact normal_action stable_chiral P

theorem section_quarter {ρ σ : Fin 4} (h : ρ ≠ σ) (V : Label) :
    sectionMap (lquarter ρ σ V) = quarter ρ σ (sectionMap V) := by
  obtain ⟨P,e⟩ := exists_raw V
  rw [section_at e,section_at (lquarter_mk _ _ _ _ e)]
  exact normal_action (stable_quarter h) P

theorem section_minimum (k : ℕ) (V : Label) : Normal k (sectionMap (part k V)) := by
  obtain ⟨P,e⟩ := exists_raw V
  rw [section_at (at_rep k e)]
  exact normal_level (piece_level k P)

end ExactContacts
