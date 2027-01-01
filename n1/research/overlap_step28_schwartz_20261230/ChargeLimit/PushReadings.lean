import ChargeLimit.PushBreaking
import ChargeLimit.EquationFitted

/-! The exact Step 25 measurements from the common coarse action. The
identity holds for arbitrary profiles, without separation or an extra contact. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable {cut : Lattice N} {w : Weight N} {O A B : Mark N}
variable {R S : GaugeField N → Grassmann N} {c : SU2 → ℝ} {β : ℝ}

open Ordered LatticeWard
open ChargeLimit.Finite
variable {k : ℕ} {J : Current N} {L : Regulators} {M : Auxiliary L}

def reading (u v : ℂ) (β : ℝ) (hc : IsCutoff c) (a : ℝ) (Z : MatrixZ) (J : Current N)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (g : Points (k+1) → ℂ) :=
  (4/β:ℂ) * (a:ℂ)^(4*k+3) *
    ∑ y : Fin k → Lattice N, ∑ x, probe a g j y x *
      normalized β hc (breaking u v β hc J (letters Z l y) x α)

theorem reading_eq (hj : Admissible J) (u v : ℂ) (β : ℝ) (hc : IsCutoff c)
    (a : ℝ) (Z : MatrixZ) (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field)
    (g : Points (k+1) → ℂ) :
    reading u v β hc a Z J α j l g = Equation.reading u v β hc a Z J α j l g := by
  have e (y : Fin k → Lattice N) (x) :=
    equality (smooth_letters Z l y).tame hj u v β hc x α
  simp only [reading,Equation.reading,Equation.sample,e]

open scoped SchwartzMap

def series (L : Regulators) (hc : IsCutoff L.c) (M : Auxiliary L) (u v : ℕ → ℂ)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (g : 𝓢(Points (k+1),ℂ))
    (n : ℕ) :=
  reading (u n) (v n) (L.β n) hc (L.a n) (L.Z n) (M n) α j l g

theorem series_eq (hc : IsCutoff L.c) (hj : ∀ n, Admissible (M n))
    (u v : ℕ → ℂ) (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field)
    (g : 𝓢(Points (k+1),ℂ)) :
    series L hc M u v α j l g = Equation.series L hc M u v α j l g :=
  funext fun n => reading_eq (hj n) _ _ _ _ _ _ _ _ _ _

/-- At an ordered test the equation coefficients, including their
relative sign, can be changed before taking the limit. This is an
identity after the signed integration for each member of the sequence. -/
theorem invariant (hc : IsCutoff L.c) (hj : ∀ n, Admissible (M n))
    (u v w z : ℕ → ℂ) (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field)
    {g : 𝓢(Points (k+1),ℂ)} (hg : TimeOrdered g) :
    series L hc M u v α j l g = series L hc M w z α j l g := by
  rw [series_eq hc hj,series_eq hc hj,Equation.series_eq hc hj u v _ _ _ hg,
    Equation.series_eq hc hj w z _ _ _ hg]

end ChargeLimit.Push
