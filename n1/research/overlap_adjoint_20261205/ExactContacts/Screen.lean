import ExactContacts.Winding
import ExactContacts.ChoiceAction

/-! # Exact coefficient projection, including the reflection reversing factor order -/

noncomputable section
open scoped Classical
open LatticeGap LatticeDag.Symmetry Recon.Quarter LatticeCharacter
open XuGap.ActualFiniteSU2OverlapU01 SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

def screen (n : ℕ) : Raw →ₗ[ℂ] Raw :=
  Wick.onLists fun l => if fits n (l.map mark) then word l else 0

theorem screen_word (n : ℕ) (l : List Factor) :
    screen n (word l) = if fits n (l.map mark) then word l else 0 :=
  Wick.on_letters (fun k => if fits n (k.map mark) then word k else 0) l

theorem screen_coeff (n : ℕ) (l : List Factor) (P : Raw) :
    coeffL l (screen n P) = if fits n (l.map mark) then coeffL l P else 0 := by
  induction P using by_words with
  | word u =>
    change coeffL l (screen n (word u)) = if fits n (l.map mark) then coeffL l (word u) else 0
    rw [screen_word]
    by_cases e : u = l
    · subst u
      split <;> first | rfl | exact map_zero _
    have z : coeffL l (word u) = 0 := (coeff_word l u).trans (if_neg e)
    rw [z,ite_self]
    split
    · exact z
    exact map_zero _
  | add P Q h k => rw [map_add,map_add,h,k,map_add]; split <;> simp
  | smul c P h => rw [map_smul,map_smul,h,map_smul]; split <;> simp

theorem screen_extent (n : ℕ) {m : List Mark} {P : Raw} (a : P ∈ extent m) :
    screen n P = if fits n m then P else 0 := by
  unfold extent at a
  induction a using Submodule.span_induction with
  | mem Q w =>
    obtain ⟨l,rfl,rfl⟩ := w
    exact screen_word _ _
  | zero => simp
  | add P Q _ _ h k => rw [map_add,h,k]; split <;> simp
  | smul c P _ h => rw [map_smul,h]; split <;> simp

theorem screen_action (n : ℕ) {σ : ℂ →+* ℂ} {T : Raw →ₛₗ[σ] Raw}
    {r : Bool} {e : Axes} (a : LetterAction T r e) (P : Raw) :
    screen n (T P) = T (screen n P) := by
  induction P using by_words with
  | word l =>
    change screen n (T (word l)) = T (screen n (word l))
    rw [screen_extent n (a.word_image l),screen_word]
    simp only [fits_sequence,apply_ite T,map_zero]
  | add P Q h k => rw [map_add,map_add,map_add,map_add,h,k]
  | smul c P h => rw [map_smulₛₗ,map_smul,map_smul,map_smulₛₗ,h]

theorem screen_raw (n : ℕ) {k : ℕ} {P : Raw} (h : P ∈ rawDim k) : screen n P ∈ rawDim k := by
  unfold rawDim at h
  induction h using Submodule.span_induction with
  | mem Q t =>
    obtain ⟨l,z,b,rfl⟩ := t
    rw [screen_word]
    split
    · exact Submodule.subset_span ⟨l,z,b,rfl⟩
    exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ u v => rw [map_add]; exact add_mem u v
  | smul c P _ u => rw [map_smul]; exact Submodule.smul_mem _ _ u

theorem screen_color (n : ℕ) (u : SU2) (P : Raw) :
    screen n (turn u P) = turn u (screen n P) := by
  refine screen_action n (T := (turn u).toLinearMap) (r := false) (e := Equiv.refl _) ?_ P
  refine ⟨map_one (turn u),map_mul (turn u),fun p => ?_⟩
  rw [AlgHom.toLinearMap_apply,Wick.turned]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (extent_atom (by simp [mark,rename]))

theorem screen_quarter (n : ℕ) (ρ σ : Fin 4) (P : Raw) :
    screen n (quarter ρ σ P) = quarter ρ σ (screen n P) := by
  refine screen_action n (T := (quarter ρ σ).toLinearMap) (r := false) (e := Equiv.swap ρ σ) ?_ P
  refine ⟨map_one (quarter ρ σ),map_mul (quarter ρ σ),fun p => ?_⟩
  rw [AlgHom.toLinearMap_apply,quarter_axis]
  exact axis_extent _ _ _ _

theorem screen_mirror (n : ℕ) (μ : Fin 4) (P : Raw) :
    screen n (refl μ P) = refl μ (screen n P) := by
  refine screen_action n (T := refl μ) (r := true) (e := Equiv.refl _) ?_ P
  refine ⟨refl_one μ,refl_mul μ,fun p => ?_⟩
  rw [refl_axis]
  exact axis_extent _ _ _ _

theorem screen_chiral (n : ℕ) (P : Raw) :
    screen n (rawQuarter P) = rawQuarter (screen n P) := by
  refine screen_action n (T := rawQuarter.toLinearMap) (r := false) (e := Equiv.refl _) ?_ P
  refine ⟨map_one rawQuarter,map_mul rawQuarter,fun p => ?_⟩
  rw [AlgHom.toLinearMap_apply,rawQuarter_gen]
  exact Submodule.smul_mem _ _ (extent_atom (by simp [mark,rename]))

theorem screen_polynomial (n : ℕ) {k : ℕ} {P : Raw} (h : P ∈ polyDim k) :
    screen n P ∈ polyDim k :=
  ⟨screen_raw n h.1,fun u => (screen_color n u P).symm.trans (congrArg _ (h.2 u))⟩

end ExactContacts
