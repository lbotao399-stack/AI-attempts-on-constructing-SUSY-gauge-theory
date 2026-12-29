import GoT.Defs

/-!
# Independent statement of the ordered-products estimate

This file imports only the original theory definitions. A position
selects a row by chirality and spin index. A fixed factor is in the
linear span of words in compactly smeared fields. The estimates on
one localized current and the global rows precede any choice of word.
-/
noncomputable section
open GoT
namespace LocalCharge

def fieldWords (T : Theory) : Submodule ℂ (Module.End ℂ T.U.smooth) :=
  Submodule.span ℂ {A | ∃ l : List (T.L × Test), (∀ p ∈ l, HasCompactSupport p.2) ∧
    A = (l.map fun p => T.field p.1 p.2).prod}

def globalRow (T : Theory) (q : Bool × Fin 2) :=
  if q.1 then T.Qb q.2 else T.Q q.2

def currentRow (T : Theory) (q : Bool × Fin 2) (u : Test) :=
  T.field (if q.1 then T.Jb 0 q.2 else T.J 0 q.2) u

structure SingleData (T : Theory) (p : ℝ) (R : ℕ → ℝ) (g : ℕ → Test) : Prop where
  exponent : 2 ≤ p
  start : 3 ≤ R 0
  next : ∀ n, Real.exp (R n ^ (2*p)) ≤ R (n+1)
  support : ∀ n, HasCompactSupport (g n)
  inside : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, InDiamond (C * (1 + R n)) (g n)
  localize : ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (q : Bool × Fin 2) n (V : T.L) (u : Test) (ρ : ℝ),
    HasCompactSupport u → InDiamond ρ u → 2 * ρ + τ < R n →
    currentRow T q (g n) * T.field V u - T.field (T.par V) u * currentRow T q (g n) =
      T.field ((if q.1 then T.δb q.2 else T.δ q.2) V) u
  vacuum : ∀ q k, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    ‖(T.U.energy k (currentRow T q (g n) T.Ω) : T.H)‖ ≤ C * R n ^ ((1:ℝ)/2 - p)
  tests : ∀ s : Finset (ℕ × ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
    s.sup (schwartzSeminormFamily ℂ E4 ℂ) (g n) ≤
      C * (R n ^ C * Real.exp (C * ((p * Real.log (R n))^3 * R n ^ (3*p/2))))
  field_bound : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (g : Test) v,
    ‖(T.U.energy k (T.field V g v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) g * ‖(T.U.energy (k + N) v : T.H)‖
  charge_vacuum : ∀ α, T.Q α T.Ω = 0 ∧ T.Qb α T.Ω = 0
  variation : ∀ α V (g : Test), T.Q α * T.field V g - T.field (T.par V) g * T.Q α =
    T.field (T.δ α V) g ∧ T.Qb α * T.field V g - T.field (T.par V) g * T.Qb α =
      T.field (T.δb α V) g
  global_bound : ∀ q k, ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v,
    ‖(T.U.energy k (globalRow T q v) : T.H)‖ ≤ C * ‖(T.U.energy l v : T.H)‖

def UniformConclusion : Prop :=
  ∀ {T : Theory} {p : ℝ} {R : ℕ → ℝ} {g : ℕ → Test},
    SingleData T p R g →
    ∀ {κ : Type} [DecidableEq κ] {w : List κ} {S : Finset κ}
      {F : κ → Module.End ℂ T.U.smooth}, w.Nodup → ∀ (ne : S.Nonempty)
      (q : κ → Bool × Fin 2), (∀ j ∈ w, j ∉ S → F j ∈ fieldWords T) →
      ∀ {v}, v ∈ T.localVectors → ∀ (k : ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ s : κ → ℕ,
        Set.InjOn s (S : Set κ) → (∀ j ∈ S, N ≤ s j) →
        ‖(T.U.energy k
          ((w.map fun j => if j ∈ S then currentRow T (q j) (g (s j)) else F j).prod v -
           (w.map fun j => if j ∈ S then globalRow T (q j) else F j).prod v) : T.H)‖ ≤
          C * R (S.inf' ne s) ^ ((1:ℝ)/2 - p)

#print axioms LocalCharge.fieldWords
#print axioms LocalCharge.globalRow
#print axioms LocalCharge.currentRow
#print axioms LocalCharge.SingleData
#print axioms LocalCharge.UniformConclusion
end LocalCharge
