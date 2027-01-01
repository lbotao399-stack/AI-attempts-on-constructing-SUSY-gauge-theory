import ChargeLimit.SusceptibilityAlgebra

/-! Keep the leading entry and control both lower terms together.
The volume factor may vary with the regulator. -/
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

variable {t : ℕ}

lemma correction (h : P.Scaling) (hv : Volume P) (j t : ℕ)
    (ha : Slow P (table h j t)) (hb : Slow P (table h (j-1) t)) :
    Slow P (fun n => table h j (t+1) n - table h (j+1) t n) := by
  have l := (subtract_slow hv (Slow.constant h (2*(j:ℝ)))).mul ha
  have r := ((Slow.constant h (j:ℝ)).mul
    ((subtract_slow hv (Slow.constant h (j:ℝ))).add (Slow.constant h 1))).mul hb
  apply vary (subtract_slow l r)
  refine Eventually.of_forall fun n => ?_
  simp only [table,step]
  abel

theorem triangle (h : P.Scaling) (hv : Volume P) (j t : ℕ) (hl : Less P (j+t)) :
    Slow P (table h j t) ↔ Bound P (j+t) := by
  induction j using Nat.strong_induction_on generalizing t with
  | h j ih =>
    cases j with
    | zero => rw [zero_add,origin]
    | succ j =>
      have a := (ih j (by omega) t (hl.le (by omega))).mpr (hl _ (by omega))
      have b := (ih (j-1) (by omega) t (hl.le (by omega))).mpr (hl _ (by omega))
      have d := correction h hv j t a b
      have e := ih j (by omega) (t+1) (hl.le (by omega))
      rw [show j+t.succ = j.succ+t by omega] at e
      rw [← e]
      constructor
      · intro ht
        simpa only [sub_add_cancel] using d.add ht
      intro ht
      simpa only [sub_sub_cancel] using subtract_slow ht d

end ChargeLimit.Susceptibility
