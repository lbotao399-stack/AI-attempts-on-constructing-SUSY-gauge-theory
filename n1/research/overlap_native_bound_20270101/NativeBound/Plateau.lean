import NativeBound.Widths
import NativeBound.Chain

/-! Use the 1/(100 j) choice of Columns (10). A fixed finite set of earlier levels may use larger constants. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {x : ℝ} {C : ℕ → ℝ} {J : ℕ → ℕ}

def delay (J : ℕ → ℕ) (s : ℕ) : ℝ :=
  1 / (100 * (J (s+1) : ℝ))

theorem delay_zero (e : Tendsto J atTop atTop) : Tendsto (delay J) atTop (𝓝 0) := by
  have k : Tendsto (fun s : ℕ => (J (s+1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (e.comp (tendsto_add_atTop_nat 1))
  exact (k.const_mul_atTop (by norm_num : (0:ℝ) < 100)).const_div_atTop 1

theorem later (m : Antitone tr.a) (e : Tendsto J atTop atTop)
    (l : ∀ᶠ s in atTop, 2 * C s ≤ ratioAt tr s ^ delay J s) :
    Slow tr (fun s => 2 * C s) := by
  intro ε h
  filter_upwards [l,(delay_zero e).eventually (gt_mem_nhds h)] with s a b
  exact a.trans (Real.rpow_le_rpow_of_exponent_le (ratio_ge m s) (le_of_lt b))

def levelTests (C : ℕ → ℝ) : ℕ → List (Layer LevelFlow.Field d) → Prop
  | _, [] => True
  | j, S :: T => Local S (C j) ∧ levelTests C (j+1) T

theorem steps (m : Antitone tr.a) (p : 1 < x) {R : List (Layer LevelFlow.Field d)}
    (a : levelTests C s R) : Checks tr (window m p) C s R := by
  induction R generalizing s with
  | nil => rw [Checks]; trivial
  | cons _ _ ih =>
    rw [levelTests] at a
    rw [Checks]
    exact ⟨ratio_ge m s,growing m p (Nat.le_succ _),a.1,ih a.2⟩

end NativeBound

#print axioms NativeBound.delay_zero
#print axioms NativeBound.later
#print axioms NativeBound.steps
