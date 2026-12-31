import ChargeLimit.EquationCompare
import ChargeLimit.WardCalibrate

/-! Normalized ordered readings on the auxiliary equations. At every order
and cutoff they agree exactly with the forward readings at the same current. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

open Filter Ordered LatticeWard
open scoped SchwartzMap
open ChargeLimit.Finite
variable {k : ℕ} {c : SU2 → ℝ} {L : Regulators} {J : Current N}
variable {M : Auxiliary L} {g : 𝓢(Points (k+1),ℂ)} {D : Data} {R : Coefficients}

def reading (u v : ℂ) (β : ℝ) (hc : IsCutoff c) (a : ℝ) (Z : MatrixZ) (J : Current N)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (g : Points (k+1) → ℂ) :=
  (4/β:ℂ) * (a:ℂ)^(4*k+3) * ∑ y : Fin k → Lattice N,
    sample u v β hc J α (letters Z l y) (probe a g j y)

theorem reading_eq (hj : Admissible J) (u v : ℂ) (β : ℝ) (hc : IsCutoff c)
    (a : ℝ) (Z : MatrixZ) (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field)
    (hg : TimeOrdered g) :
    reading u v β hc a Z J α j l g = measured β hc a Z J α j l g := by
  unfold reading measured
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun y _ =>
    replace hj u v β hc α Z l (probe_zero hg a j y))

def series (L : Regulators) (hc : IsCutoff L.c) (M : Auxiliary L) (u v : ℕ → ℂ)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (g : 𝓢(Points (k+1),ℂ))
    (n : ℕ) :=
  reading (u n) (v n) (L.β n) hc (L.a n) (L.Z n) (M n) α j l g

theorem series_eq (hc : IsCutoff L.c) (hj : ∀ n, Admissible (M n)) (u v : ℕ → ℂ)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (hg : TimeOrdered g) :
    series L hc M u v α j l g = measuredSequence L hc M α j l g :=
  funext fun n => reading_eq (hj n) _ _ _ _ _ _ _ _ _ hg

theorem limit {α : Fin 4} {j : Fin (k+1)} {l : Fin k → Paper.Field}
    (h : Calibrated L M D R α j l) (hl : L.Scaling) (hj : ∀ n, Admissible (M n))
    (hg : TimeOrdered g) (u v : ℕ → ℂ) :
    Tendsto (series L hl.cutoff M u v α j l g) atTop (𝓝 (divergenceAt D R α j l g)) := by
  rw [series_eq _ hj _ _ _ _ _ hg]
  exact h.divergence hl hj hg

end ChargeLimit.Equation
