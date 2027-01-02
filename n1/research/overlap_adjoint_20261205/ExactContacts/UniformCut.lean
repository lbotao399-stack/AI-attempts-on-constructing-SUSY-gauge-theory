import ExactContacts.RunningWindow

/-!
# A common subsequence for finitely many eventual requirements at each stage
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

theorem increasing_cut {A : ℕ → ℕ → Prop} (e : ∀ j : ℕ, ∀ᶠ N in atTop, A j N) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j, A j (s j) := by
  choose k h using fun j => eventually_atTop.mp (e j)
  let s : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (k 0)
    (fun j v => max (v+1) (k (j+1)))
  refine ⟨s,strictMono_nat_of_lt_succ (fun j => ?_),fun j => h j (s j) ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self (s j)) (le_max_left _ _)
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_right _ _

variable (F : CouplingFamily)

theorem joint_cut (R : ℕ → ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j, ∀ i ≤ j,
      R j ≤ ((F.tr F.lo).size i (s j):ℝ)^2 *
        (width F i (s j) (1/(j+1:ℝ))/2) := by
  refine increasing_cut (A:=fun j N => ∀ i ≤ j, R j ≤ ((F.tr F.lo).size i N:ℝ)^2 *
      (width F i N (1/(j+1:ℝ))/2)) ?_
  intro j
  have a : ∀ᶠ N in atTop, ∀ i ∈ Finset.range (j+1),
      (2*|R j| * (j+1:ℝ))^2 ≤ (F.tr F.lo).β i N :=
    (eventually_all_finset _).mpr fun i _ => (running _ i).eventually_ge_atTop _
  filter_upwards [a] with N v i k
  have b := v i (Finset.mem_range.mpr (Nat.lt_succ_of_le k))
  have h := (Real.le_sqrt (by positivity) ((sq_nonneg _).trans b)).mpr b
  have p : 0 < ((F.tr F.lo).size i N:ℝ) := by
    exact_mod_cast NeZero.pos _
  rw [width,radius,←mul_div_assoc,mul_div_cancel₀ _ (by positivity : ((F.tr F.lo).size i N:ℝ)^2 ≠ 0)]
  apply (le_abs_self _).trans
  rw [le_div_iff₀ (by norm_num),div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  linarith only [h]

end TiltLaw

end ExactContacts.Curvature
