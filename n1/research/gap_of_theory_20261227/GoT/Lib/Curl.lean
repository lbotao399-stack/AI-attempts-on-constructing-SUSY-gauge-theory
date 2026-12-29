import GoT.Compat
import GoT.Lib.Terms

/-!
# The four estimates on the curl

-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- The bound without the small factor. [MG Uniform separation, after (9)] -/
def Theory.CurlBounded (T : Theory) : Prop :=
  ∀ h : Test, Plateau h → ∃ C : ℝ, ∃ E₀ > 0, ∀ E, 0 < E → E ≤ E₀ → ∀ v w : T.U.smooth,
    (v : T.H) ∈ T.U.low E → (w : T.H) ∈ T.U.low E →
      ‖⟪(w : T.H), (T.field T.curl h v : T.H)⟫_ℂ‖ ≤ C * E ^ (9 / 2 : ℝ) * ‖(v : T.H)‖ * ‖(w : T.H)‖

/-- The part of the curl with transfer at most `2 t`. [(9) there at `L = 1`, summed over shells] -/
def Theory.CurlShell (T : Theory) : Prop :=
  ∀ h : Test, (∀ p, 2 ≤ ‖p‖ → PoincareRep.symbol h p = 0) → ∃ C : ℝ, ∃ E₀ > 0,
    ∀ t E : ℝ, 0 < t → t ≤ E → E ≤ E₀ → ∀ h' : Test, (∀ x, h' x = (t : ℂ) ^ 4 * h (t • x)) →
    ∀ v w : T.U.smooth, (v : T.H) ∈ T.U.low E → (w : T.H) ∈ T.U.low E →
      ‖⟪(w : T.H), (T.field T.curl h' v : T.H)⟫_ℂ‖ ≤
        C * E ^ (3 : ℝ) * t ^ (3 / 2 : ℝ) * ‖(v : T.H)‖ * ‖(w : T.H)‖

/-- Two bands of energy `E L`, one shell of transfer `E s`, then `E → 0`. [(10) there] -/
def Theory.CurlShellLimit (T : Theory) : Prop :=
  ∀ h : Test, (∀ p, ‖p‖ ≤ 1 / 2 ∨ 2 ≤ ‖p‖ → PoincareRep.symbol h p = 0) → ∃ C : ℝ,
    ∀ L s ε : ℝ, 0 < L → 0 < s → 0 < ε → ∃ E₀ > 0, ∀ E, 0 < E → E ≤ E₀ →
    ∀ h' : Test, (∀ x, h' x = ((E * s : ℝ) : ℂ) ^ 4 * h ((E * s) • x)) →
    ∀ v w : T.U.smooth, (v : T.H) ∈ T.U.low (E * L) → (w : T.H) ∈ T.U.low (E * L) →
      ‖⟪(w : T.H), (T.field T.curl h' v : T.H)⟫_ℂ‖ ≤
        (C * (L * s ^ (7 / 2 : ℝ) + s ^ (9 / 2 : ℝ)) + ε) * E ^ (9 / 2 : ℝ) *
          ‖(v : T.H)‖ * ‖(w : T.H)‖

/-- `CurlSmall` when one of the two vectors is the vacuum. [(11) there] -/
def Theory.CurlVacuum (T : Theory) : Prop :=
  ∀ h : Test, Plateau h → ∀ ε > 0, ∃ E₀ > 0, ∀ E, 0 < E → E ≤ E₀ → ∀ w : T.U.smooth,
    (w : T.H) ∈ T.U.low E →
      ‖⟪(w : T.H), (T.field T.curl h T.Ω : T.H)⟫_ℂ‖ ≤ ε * E ^ (9 / 2 : ℝ) * ‖(w : T.H)‖ ∧
      ‖⟪(T.Ω : T.H), (T.field T.curl h w : T.H)⟫_ℂ‖ ≤ ε * E ^ (9 / 2 : ℝ) * ‖(w : T.H)‖

end GoT
