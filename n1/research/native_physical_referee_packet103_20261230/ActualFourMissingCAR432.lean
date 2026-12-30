import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace ActualFourMissingCAR432

variable {I : Type*} [DecidableEq I]

/-- Literal coordinate creators/removers after graph conjugation.
true = create; false = remove. -/
abbrev SlotAction (I : Type*) := Bool × I

def step (S : Finset I) (a : SlotAction I) : Finset I :=
  if a.1 then insert a.2 S else S.erase a.2

def evolve (S : Finset I) : List (SlotAction I) → Finset I
  | [] => S
  | a::as => evolve (step S a) as

/-- Number of true creations in the actual four-dimensional missing
paired coordinate set (removal is never counted). -/
def creationCount (E : Finset I) : List (SlotAction I) → ℕ
  | [] => 0
  | a::as => (if a.1 ∧ a.2∈E then 1 else 0)+creationCount E as

theorem step_missing_card_bound (S E : Finset I) (a : SlotAction I) :
    ((step S a)∩E).card≤(S∩E).card+
      (if a.1 ∧ a.2∈E then 1 else 0) := by
  rcases a with ⟨b,i⟩
  cases b
  · simp only [step,Bool.false_eq_true,if_false,false_and,add_zero]
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_inter,Finset.mem_erase] at hj ⊢
    exact ⟨hj.1.2,hj.2⟩
  · by_cases h : i∈E
    · simp only [step,if_true,true_and,h]
      have hs : insert i S ∩ E ⊆ insert i (S∩E) := by
        intro j hj
        simp only [Finset.mem_inter,Finset.mem_insert] at hj ⊢
        tauto
      exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    · simp only [step,if_true,true_and,h,if_false,add_zero]
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_inter,Finset.mem_insert] at hj ⊢
      have hne : j≠i := by intro he; subst j; exact h hj.2
      exact ⟨hj.1.resolve_left hne,hj.2⟩

theorem evolve_missing_card_bound (S E : Finset I) (as : List (SlotAction I)) :
    ((evolve S as)∩E).card≤(S∩E).card+creationCount E as := by
  induction as generalizing S with
  | nil => simp [evolve,creationCount]
  | cons a as ih =>
    simp only [evolve,creationCount]
    have h := (ih (step S a)).trans
      (Nat.add_le_add_right (step_missing_card_bound S E a) (creationCount E as))
    omega

/-- Exact support of an actual nonzero coordinate CAR word: a
creation on an occupied slot or annihilation on an empty slot
gives zero, not a new guessed state. -/
def validRun (S : Finset I) : List (SlotAction I) → Option (Finset I)
  | [] => some S
  | a::as =>
      if a.1 then
        if a.2∈S then none else validRun (insert a.2 S) as
      else
        if a.2∈S then validRun (S.erase a.2) as else none

theorem validRun_support (S T : Finset I) (as : List (SlotAction I))
    (h : validRun S as=some T) : evolve S as=T := by
  induction as generalizing S with
  | nil => simpa [validRun,evolve] using h
  | cons a as ih =>
    unfold validRun at h
    unfold evolve step
    split_ifs at h ⊢ with h1 h2 <;> try contradiction
    · exact ih _ h
    · exact ih _ h

/-- The literal coordinate monomial can fill the missing E only if
it contains at least |E| actual E creations. All removals, even in E,
are allowed and cannot reduce this requirement. -/
theorem valid_fill_missing_creations (O T E : Finset I)
    (as : List (SlotAction I)) (hO : Disjoint O E) (hE : E⊆T)
    (h : validRun O as=some T) :
    E.card≤creationCount E as := by
  have hrun := validRun_support O T as h
  have hcount := evolve_missing_card_bound O E as
  rw [hrun,Finset.inter_eq_right.mpr hE,Finset.disjoint_iff_inter_eq_empty.mp hO,
    Finset.card_empty,zero_add] at hcount
  exact hcount

theorem four_missing_no_read (O T E : Finset I)
    (as : List (SlotAction I)) (hO : Disjoint O E) (hE : E⊆T)
    (h4 : E.card=4) (hfew : creationCount E as<4) :
    validRun O as≠some T := by
  intro h
  have q := valid_fill_missing_creations O T E as hO hE h
  rw [h4] at q
  omega

end ActualFourMissingCAR432
#print axioms ActualFourMissingCAR432.step_missing_card_bound
#print axioms ActualFourMissingCAR432.evolve_missing_card_bound
#print axioms ActualFourMissingCAR432.validRun_support
#print axioms ActualFourMissingCAR432.valid_fill_missing_creations
#print axioms ActualFourMissingCAR432.four_missing_no_read

