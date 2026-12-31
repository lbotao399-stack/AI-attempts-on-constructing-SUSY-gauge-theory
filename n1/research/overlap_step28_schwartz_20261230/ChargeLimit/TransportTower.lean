import ChargeLimit.TransportInverse
import ChargeLimit.TransportCap

/-! Fixed cutoff, period and output spin. Spaces may vary with the level. Only the stated finite interval carries hypotheses. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}

structure Prices where
  A : ℕ → ℝ
  B : ℕ → ℝ
  L : ℕ → ℝ
  H : ℕ → ℝ

def Prices.cost (p : Prices) (s : ℕ) := cap (p.B s)

structure Tower (E : ℕ → Type) [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)] where
  read : ∀ s, E s →ₗ[ℂ] Read
  raw : ∀ s, Read →ₗ[ℂ] E s
  step : ∀ s, E (s+1) →ₗ[ℂ] E s

variable (T : Tower E)

def Tower.matrix (s : ℕ) (D : Read →ₗ[ℂ] E (s+1)) : Slow :=
  (T.read s).comp ((T.step s).comp D)

def Tower.lower (s : ℕ) (D : Read →ₗ[ℂ] E (s+1)) : Read →ₗ[ℂ] E s :=
  (T.step s).comp (D.comp (back (T.matrix s D)))

def Tower.atDepth (T : Tower E) : ℕ → ∀ s, Read →ₗ[ℂ] E s
  | 0, s => T.raw s
  | k+1, s => T.lower s (T.atDepth k (s+1))

def Tower.lift (N s : ℕ) := T.atDepth (N-s) s

def Tower.M (N s : ℕ) := T.matrix s (T.lift N (s+1))

lemma Tower.lift_top (N : ℕ) : T.lift N N = T.raw N := by
  rw [lift,Nat.sub_self,atDepth]

lemma Tower.lift_step (h : s < N) :
    T.lift N s = T.lower s (T.lift N (s+1)) := by
  rw [lift,show N-s = N-(s+1)+1 by omega,atDepth]
  rfl

structure Frame (p : Prices) (s : ℕ) : Prop where
  one : 1 ≤ p.A s
  right : ∀ x, T.read s (T.raw s x) = x
  read : ∀ v, ‖T.read s v‖ ≤ p.A s * ‖v‖
  raw : ∀ x, ‖T.raw s x‖ ≤ p.A s * ‖x‖

structure Step (p : Prices) (s : ℕ) : Prop where
  parent : p.A s ≤ p.B s
  child : p.A (s+1) ≤ p.B s
  ratio : Ratio (p.cost s) (p.L s)
  raw : Near (p.B s) (p.L s) (p.H s) (T.matrix s (T.raw (s+1)))
  image : ∀ x, Real.sqrt (p.L s) * ‖T.step s (T.raw (s+1) x)‖ ≤ p.A s * ‖x‖
  zero : ∀ v, T.read (s+1) v = 0 →
    Real.sqrt (p.L s) * ‖T.step s v‖ ≤ p.B s / p.L s * ‖v‖

structure Estimates (p : Prices) (N : ℕ) : Prop where
  frame : ∀ s, s ≤ N → Frame T p s
  step : ∀ s, s < N → Step T p s

end ChargeLimit.Transport
