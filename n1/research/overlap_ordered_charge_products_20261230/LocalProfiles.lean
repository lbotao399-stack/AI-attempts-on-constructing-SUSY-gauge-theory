import SmoothOperators
import RadiusChoice
import ProfileGraph

/-!
# Analytic inputs to the ordered-product limit

Only the vacuum rate, locality on a single fixed field label,
and single-operator graph bounds are required. The localized smears
are on the very same domain as the global rows.
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

/-- Test the time and space margins together. -/
def diamond (x : E4) := |x 0| + ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => x j.succ)‖

def Inside (g : Test) (r : ℝ) : Prop := ∀ x ∈ tsupport g, diamond x < r

theorem compact_inside (g : Test) (c : HasCompactSupport g) : ∃ r : ℝ, Inside g r := by
  have cont : Continuous diamond := by
    have h : Continuous (fun x : E4 =>
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun j => x j.succ)) :=
      (PiLp.continuous_equiv_symm 2 (fun _ : Fin 3 => ℝ)).comp
        (show Continuous (fun x : E4 => fun j : Fin 3 => x j.succ) by fun_prop)
    exact Continuous.add (by fun_prop) h.norm
  obtain ⟨r,b⟩ := (c.isCompact.image cont).bddAbove
  exact ⟨r+1,fun x hx => (b ⟨x,hx,rfl⟩).trans_lt (lt_add_one _)⟩

def current (T : Theory) (q : Row) : T.L :=
  if q.1 then T.Jb 0 q.2 else T.J 0 q.2

def localized (T : Theory) (g : ℕ → Test) (q : Row) (n : ℕ) :=
  T.field (current T q) (g n)

/-- The localized row minus the global row, not a commutator. -/
def error (T : Theory) (g : ℕ → Test) (q : Row) (n : ℕ) :=
  localized T g q n - charge T q

structure Inputs (T : Theory) (p : ℝ) (R : ℕ → ℝ) (g : ℕ → Test) : Prop where
  rules : Rules T
  schedule : Schedule p R
  support : ∀ n, HasCompactSupport (g n)
  inside : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, Inside (g n) (C * (1 + R n))
  localize : ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (q : Row) n (V : T.L) (u : Test) (ρ : ℝ),
    HasCompactSupport u → Inside u ρ → 2 * ρ + τ < R n →
    error T g q n * T.field V u = T.field (T.par V) u * error T g q n
  vacuum : ∀ q k, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    (graph T).p k (localized T g q n T.Ω) ≤ C * weight p (R n)
  profiles : ∀ V : T.L, (graph T).Profiles p R (fun n => T.field V (g n))
  global_bound : ∀ q k, ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v,
    (graph T).p k (charge T q v) ≤ C * (graph T).p l v

#print axioms LocalCharge.diamond
#print axioms LocalCharge.Inside
#print axioms LocalCharge.compact_inside
#print axioms LocalCharge.current
#print axioms LocalCharge.localized
#print axioms LocalCharge.error
#print axioms LocalCharge.Inputs
end LocalCharge
