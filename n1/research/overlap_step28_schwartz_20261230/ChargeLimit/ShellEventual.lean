import ChargeLimit.ShellGrid
import ChargeLimit.ShellZero

/-! The same finite comparison holds eventually on a common compact
subset of the chamber for every test and every marked slot at once. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

variable {P : Regulators} {l : Fin k → Paper.Field} {u v : ℕ → ℂ} {e : Option Bool}
  {g : 𝓢(Points (k+1),ℂ)} {K : Set (Points (k+1))} {α : Fin 4} {r : Fin (k+1)}

open LatticeWard (Auxiliary Admissible Calibrated Coefficients divergenceAt)
variable {J : Auxiliary P} {D : Data} {A : Coefficients}

def centered (P : Regulators) (hc : IsCutoff P.c) (J : Auxiliary P) (u v : ℕ → ℂ)
    (e : Option Bool) (α : Fin 4) (r : Fin (k+1)) (l : Fin k → Paper.Field)
    (g : 𝓢(Points (k+1),ℂ)) (n : ℕ) :=
  measure (P.a n) (u n) (v n) e (P.β n) hc (P.Z n) (J n) α r l g

theorem compact (h : P.Scaling) (hj : ∀ n, Admissible (J n)) (hl : ∀ n, Local (J n))
    (hp : Allowed P e) (hc : IsCompact K) (ho : K ⊆ chamber (k+1)) :
    ∀ᶠ n in atTop, ∀ (u v : ℕ → ℂ) (α : Fin 4) (r : Fin (k+1)) (g : 𝓢(Points (k+1),ℂ)),
      tsupport g ⊆ K →
      centered P h.cutoff J u v e α r l g n =
        series P h.cutoff u v e α r l g n + Equation.series P h.cutoff J u v α r l g n := by
  obtain ⟨δ,hd,hg⟩ := gap hc ho
  obtain ⟨R,hR⟩ := box hc
  filter_upwards [hp,h.spacing.eventually (gt_mem_nhds hd),
    h.period.eventually (eventually_gt_atTop (4*R))] with n hn ha hr
  exact fun u v α r g hs => difference (Z:=P.Z n) (l:=l) (hj n) (hl n) (u n) (v n) (P.β n) h.cutoff hn α r (h.positive n)
    hr ho hR ha hg hs

end ChargeLimit.Separated
