import ChargeLimit.SusceptibilityOne
import ChargeLimit.SusceptibilityShift

/-! A lower triangular change of variables preserves subexponential
growth. The diagonal entries are constant factorials. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

open ScalarMass (mean)
open Finite (IndexWindow)
variable {κ : SU2 → ℝ} {β : ℝ}

open Filter Ordered
open scoped Topology
open Separated (Slow Moments)
variable {P : Regulators} {k n : ℕ}

variable {f g : ℕ → ℝ}

lemma subtract_slow (hf : Slow P f) (hg : Slow P g) : Slow P (fun n => f n - g n) := by
  intro ε he
  simpa only [_root_.sub_mul,sub_zero] using (hf ε he).sub (hg ε he)

lemma vary (hf : Slow P f) (h : ∀ᶠ n in atTop, f n = g n) : Slow P g :=
  fun ε he => (hf ε he).congr' (h.mono fun n hn => by dsimp only; rw [hn])

def table (h : P.Scaling) (j t n : ℕ) :=
  entry (P.N n) (P.β n) h.cutoff j t

theorem origin (h : P.Scaling) (t : ℕ) : Slow P (table h 0 t) ↔ Bound P t := by
  unfold table Bound
  simp only [initial]
  constructor
  · intro he
    have hp : (t.factorial:ℝ) ≠ 0 := by positivity
    simpa only [inv_mul_cancel_left₀ hp] using (Slow.constant h (t.factorial:ℝ)⁻¹).mul he
  exact fun he => (Slow.constant h _).mul he

def Less (P : Regulators) (d : ℕ) := ∀ i < d, Bound P i

lemma Less.le (hl : Less P j) (hk : k ≤ j) : Less P k :=
  fun i hi => hl i (hi.trans_le hk)

end ChargeLimit.Susceptibility
