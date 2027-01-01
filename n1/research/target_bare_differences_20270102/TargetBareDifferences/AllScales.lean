import TargetBareDifferences.Columns

/-! Necessary and sufficient data on the original 26 columns for all lattices simultaneously. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction
open TargetProductBridge Filter
open TargetBareClover (reference ColumnsMap descends allowed extend extend_on
  restriction equivariant commutes extend_real)

abbrev Fits := ℕ → ℕ → ColumnsMap

def depth : ℕ := Classical.choose depths.exists

theorem usable : ready depth := Classical.choose_spec depths.exists

def D := coordinate depth

def realize (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (f : Fits) := chooseMix depth p N f

def realizes (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (f : Fits) :
    BareCentralDiff p N (realize p N f) :=
  adaptedCentral depth p N (fun m n => extend (f m n))

theorem same_D (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (f : Fits) : (realizes p N f).D = D := rfl

def valid (f : Fits) := ∀ m n, descends (f m n) ∧ Equivariant (f m n)

def realRows (f : Fits) :=
  ∀ m n u, BareReflected (f m n u) (f m n (labelAdjoint u))

theorem actual_turns (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) {f : Fits} (hf : valid f) (m n : ℕ) :
    allowed (realize p N f m n) :=
  (row_laws (f := f) usable (hf m n).1 (hf m n).2).1

theorem actual_columns (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) {f : Fits} (hf : valid f) (m n : ℕ) :
    (realize p N f m n).comp reference = f m n :=
  (row_laws (f := f) usable (hf m n).1 (hf m n).2).2.1

theorem actual_star (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) {f : Fits} (hf : valid f)
    (r : realRows f) (m n : ℕ) : commutesStar (realize p N f m n) :=
  (row_laws (f := f) usable (hf m n).1 (hf m n).2).2.2 (r m n)

theorem criterion (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (f : Fits) :
    (∃ (H : ℕ → ℕ → End) (law : BareCentralDiff p N H),
      law.D = D ∧ (∀ m n, allowed (H m n)) ∧ ∀ m n, (H m n).comp reference = f m n)
      ↔ valid f := by
  constructor
  · rintro ⟨H,_,_,a,c⟩ m n
    rw [← c m n]
    exact restriction (a m n)
  · intro h
    exact ⟨_,realizes p N f,rfl,actual_turns p N h,actual_columns p N h⟩

theorem real_criterion (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (f : Fits) :
    (∃ (H : ℕ → ℕ → End) (law : BareCentralDiff p N H),
      law.D = D ∧ (∀ m n, allowed (H m n)) ∧ (∀ m n, (H m n).comp reference = f m n) ∧
      ∀ m n, commutesStar (H m n))
      ↔ valid f ∧ realRows f := by
  constructor
  · rintro ⟨H,q,b,a,c,g⟩
    refine ⟨(criterion p N f).mp ⟨H,q,b,a,c⟩,?_⟩
    intro m n u
    rw [← c m n]
    exact g m n _ _ (TargetBareClover.reflected u)
  · rintro ⟨h,r⟩
    exact ⟨_,realizes p N f,rfl,actual_turns p N h,actual_columns p N h,actual_star p N h r⟩

end
end TargetBareDifferences

#print axioms TargetBareDifferences.Fits
#print axioms TargetBareDifferences.depth
#print axioms TargetBareDifferences.usable
#print axioms TargetBareDifferences.D
#print axioms TargetBareDifferences.realize
#print axioms TargetBareDifferences.realizes
#print axioms TargetBareDifferences.same_D
#print axioms TargetBareDifferences.valid
#print axioms TargetBareDifferences.realRows
#print axioms TargetBareDifferences.actual_turns
#print axioms TargetBareDifferences.actual_columns
#print axioms TargetBareDifferences.actual_star
#print axioms TargetBareDifferences.criterion
#print axioms TargetBareDifferences.real_criterion
