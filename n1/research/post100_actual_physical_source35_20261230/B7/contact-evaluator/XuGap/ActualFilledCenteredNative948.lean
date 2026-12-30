import XuGap.ActualMicroscopicRowsU01
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Literal native U01 centered ordinary slot evaluator. The actual source
left-contact inverse exp(−J) has an additional (−1)^p when p pairs are
removed and ordinary slot order restored; hence +J for each pair here.
A general parity proof and full generated physical field equality remain
separate. No arbitrary gauge density or filled numerator is used. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
namespace XuGap.ActualFilledCenteredNative948
variable {n : ℕ} [NeZero n]
abbrev NativeRow (n : ℕ) := Slot n → ℂ
abbrev Obs (n : ℕ) := FreeAlgebra ℂ (Slot n)

def row (f : NativeRow n) : Obs n := ∑ i, f i • FreeAlgebra.ι ℂ i

/-- Actual U01 fixed charge, with the sign of its inverse. -/
def fineContact (f g : NativeRow n) : ℂ :=
  ∑ i : Slot n, ∑ j : Slot n, f i * (-(charge (n := n) i j)) * g j

/-- Exact finite-site interfield contact vanishes on disjoint actual row support.
No assertion of disjoint gauge-law independence is involved. -/
theorem fineContact_zero_of_site_disjoint (f g : NativeRow n)
    (h : ∀ i j : Slot n, i.1 = j.1 → f i = 0 ∨ g j = 0) :
    fineContact f g = 0 := by
  unfold fineContact
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hsite : i.1 = j.1
  · rcases h i j hsite with hf | hg
    · simp [hf]
    · simp [hg]
  · simp [charge, liftSpin, hsite]

/-- Explicit finite ordered matching recursion on genuine native row lists. -/
def centeredAux (J : NativeRow n → NativeRow n → ℂ) :
    ℕ → List (NativeRow n) → Obs n
  | 0, _ => 0
  | _+1, [] => 1
  | fuel+1, f :: fs =>
      row f * centeredAux J fuel fs +
        ∑ j : Fin fs.length,
          ((-1 : ℂ)^j.val * J f (fs.get j)) •
            centeredAux J fuel (fs.eraseIdx j.val)

def centered (fs : List (NativeRow n)) : Obs n := centeredAux fineContact (fs.length+1) fs

theorem centered_empty : centered ([] : List (NativeRow n)) = 1 := rfl

theorem centered_single (f : NativeRow n) : centered [f] = row f := by
  simp [centered, centeredAux]

theorem centered_pair (f g : NativeRow n) :
    centered [f,g] =
      row f * row g + algebraMap ℂ (Obs n) (fineContact f g) := by
  simp [centered, centeredAux, Fin.sum_univ_succ, Algebra.smul_def]

/-- Same actual ordinary U01 signed rows as the draft Fields.spinDiffs. -/
def spinDiffs (U : Config n) (ds : List (Fin 4)) : Op n :=
  ds.foldr (fun μ M => wilsonDiff U μ * M) 1

def currentSpinRow (U : Config n) (x : Site n) (ds : List (Fin 4))
    (α : Fin 4) (a : Fin 3) : NativeRow n := spinDiffs U ds (x, α, a)

theorem currentSpinRow_nil (U : Config n) (x : Site n) (α : Fin 4) (a : Fin 3) :
    currentSpinRow U x [] α a = (1 : Op n) (x,α,a) := rfl

#print axioms fineContact
#print axioms fineContact_zero_of_site_disjoint
#print axioms centered_empty
#print axioms centered_single
#print axioms centered_pair
#print axioms currentSpinRow_nil
end XuGap.ActualFilledCenteredNative948
end
