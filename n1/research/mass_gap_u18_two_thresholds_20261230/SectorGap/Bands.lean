import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a strip of couplings to the full interval

A move to the preceding period costs a fixed volume ratio of 81.
The offset has a positive lower bound. The number of moves needed is
therefore independent of the period and cutoff. The growth exponent
is reduced before asking for any estimate at the shorter period.
-/

noncomputable section
open Filter
namespace SectorGap.Bands

def Transport (X : ℕ → ℝ → ℝ → ℝ → Prop) (C d B : ℝ) : Prop :=
  ∀ i x H e, X (i+1) x H e → C < x →
    ∃ y H', y ≤ x-d ∧ H' ≤ B+81*H ∧ X i y H' (81*e)

def Growth (X : ℕ → ℝ → ℝ → ℝ → Prop) (C : ℝ) : Prop :=
  ∀ η > 0, ∃ M : ℝ, ∀ i x H e, X i x H e → i = 0 ∨ x ≤ C → |e| ≤ M * Real.exp (η*H)

def Sign (X : ℕ → ℝ → ℝ → ℝ → Prop) (C : ℝ) : Prop :=
  ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x H e, X i x H e → x ≤ C → H ≤ K → -e ≤ ε

variable {X : ℕ → ℝ → ℝ → ℝ → Prop} {C d B : ℝ}

theorem price {e M η H H' : ℝ} (p : 0 ≤ η) (u : H' ≤ B+81*H)
    (bound : |81*e| ≤ M * Real.exp (η/81*H')) :
    |e| ≤ (max M 0 * Real.exp (η/81*B)) * Real.exp (η*H) := by
  have q : η/81*H' ≤ η/81*B + η*H := by linarith only [mul_le_mul_of_nonneg_left u p]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 81)] at bound
  rw [mul_assoc,← Real.exp_add]
  exact le_trans (by linarith [abs_nonneg e] : |e| ≤ M * Real.exp (η/81*H'))
    (mul_le_mul (le_max_left M 0) (Real.exp_le_exp.mpr q) (Real.exp_pos _).le (le_max_right _ _))

theorem Growth.more (h : Growth X C) (t : Transport X C d B) (n : ℕ) :
    Growth X (C + n*d) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro η hp
    obtain ⟨M,a⟩ := h η hp
    obtain ⟨N,b⟩ := ih (η/81) (by positivity)
    refine ⟨max M (max N 0 * Real.exp (η/81*B)),fun i x H e u g => ?_⟩
    by_cases v : i = 0 ∨ x ≤ C
    · exact (a i x H e u v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    push_neg at v
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero v.1
    obtain ⟨y,H',r,w,l⟩ := t i x H e u v.2
    have k := g.resolve_left v.1
    rw [Nat.cast_succ] at k
    have q := b i y H' _ l (Or.inr (by linarith))
    exact (price hp.le w q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

theorem Sign.more (h : Sign X C) (t : Transport X C d B) (n : ℕ) :
    Sign X (C+n*d) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro K ε he
    have old := ih (B+81*K) (81*ε) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.1 old
    filter_upwards [h K ε he,eventually_ge_atTop (N+1)] with i here hi
    intro x H e u v w
    by_cases a : x ≤ C
    · exact here x H e u a w
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨y,H',r,z,l⟩ := t i x H e u (lt_of_not_ge a)
      rw [Nat.cast_succ] at v
      have b := hN i (Nat.le_of_succ_le_succ hi) y H' _ l (by linarith) (by linarith)
      linarith

theorem cover (C D : ℝ) (hd : 0 < d) : ∃ n : ℕ, D ≤ C + (n:ℝ)*d := by
  obtain ⟨n,h⟩ := exists_nat_gt ((D-C)/d)
  rw [div_lt_iff₀ hd] at h
  exact ⟨n,by linarith⟩

end SectorGap.Bands

#print axioms SectorGap.Bands.price
#print axioms SectorGap.Bands.Growth.more
#print axioms SectorGap.Bands.Sign.more
#print axioms SectorGap.Bands.cover
