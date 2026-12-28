import XuGap.WordResponse

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Ordered coordinate tensor of a residual functional

No factorial or sort is introduced. The same coordinate can appear
at different positions, in which case alternation may kill the term.
-/

variable {I : Type} [Fintype I] [DecidableEq I]

def coordinateSum : ℕ → (List (Test I) → ℝ) → ℝ
  | 0, F => F []
  | k+1, F => ∑ i : I, coordinateSum k (fun l => F (unitRow i :: l))

theorem coordinate_mono (k : ℕ) {F G : List (Test I) → ℝ} (h : ∀ l, F l ≤ G l) :
    coordinateSum k F ≤ coordinateSum k G := by
  induction k generalizing F G with
  | zero => exact h []
  | succ k ih =>
    rw [coordinateSum,coordinateSum]
    exact sum_le_sum fun i _ => ih fun l => h (unitRow i :: l)

theorem coordinate_nn (k : ℕ) {F : List (Test I) → ℝ} (h : ∀ l, 0 ≤ F l) :
    0 ≤ coordinateSum k F := by
  induction k generalizing F with
  | zero => exact h []
  | succ k ih =>
    rw [coordinateSum]
    exact sum_nonneg fun i _ => ih fun l => h (unitRow i :: l)

theorem coordinate_exchange {J : Type} (k : ℕ) (S : Finset J) (F : J → List (Test I) → ℝ) :
    ∑ j ∈ S, coordinateSum k (F j) = coordinateSum k (fun l => ∑ j ∈ S, F j l) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    simp only [coordinateSum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => ih (fun j l => F j (unitRow i :: l))

theorem coordinate_step (k : ℕ) (F : List (Test I) → ℝ) :
    coordinateSum (k+1) F = coordinateSum k (fun l => ∑ i : I, F (unitRow i :: l)) := by
  rw [coordinateSum,coordinate_exchange k univ (fun i l => F (unitRow i :: l))]

def front (W : Ket I) (x : Test I) : Ket I := W.comp (LinearMap.mulLeft ℂ (gen x))

omit [Fintype I] [DecidableEq I] in
theorem front_read (W : Ket I) (x : Test I) (l : List (Test I)) :
    front W x (letters l) = W (letters (x :: l)) := rfl

def tensorPower (W : Ket I) (k : ℕ) (l : List (Test I)) :=
  coordinateSum k (fun p => Complex.normSq (W (letters (p ++ l))))

theorem tensorPower_nn (W : Ket I) (k : ℕ) (l : List (Test I)) : 0 ≤ tensorPower W k l :=
  coordinate_nn _ fun _ => Complex.normSq_nonneg _

theorem tensorPower_one (W : Ket I) (l : List (Test I)) :
    tensorPower W 1 l = rowPower (response W l) := by
  rw [tensorPower,coordinateSum]
  rfl

#print axioms XuGap.OriginalMeasure.Occupied.coordinate_mono
#print axioms XuGap.OriginalMeasure.Occupied.coordinate_nn
#print axioms XuGap.OriginalMeasure.Occupied.coordinate_exchange
#print axioms XuGap.OriginalMeasure.Occupied.coordinate_step
#print axioms XuGap.OriginalMeasure.Occupied.front_read
#print axioms XuGap.OriginalMeasure.Occupied.tensorPower_nn
#print axioms XuGap.OriginalMeasure.Occupied.tensorPower_one

end XuGap.OriginalMeasure.Occupied
