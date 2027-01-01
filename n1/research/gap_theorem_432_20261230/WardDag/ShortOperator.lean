import GoT.Lib.Block
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N14.** At time zero the remainder of the expansion is a bounded operator between energy powers, of size `s^δ`,
for any limit `Pr` of the smeared products between vectors of bounded energy. Upstream's two-point product
(`FieldApprox.pair_limit`, one energy cut at a time) is to be shown to be such a limit in the adapter.
Depends: `PointBlocks` (proved). SYM: `expansion` (`remainder`).
Source: OA Energy norm, Theorem 2 (5) and §6. Rows 11, 12 (`ShortRadial`, `ShortGradient`, `SpacelikeTrace`); Q-a. -/
def Ward.ShortOperator : Prop := ∀ T : Theory, Core T → ∀ (n m : ℕ) (S : T.ShortDistance n m),
  ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, ∃ (C δ r : ℝ) (N : ℕ), 0 < δ ∧ 0 < r ∧
  ∀ s, 0 < s → s ≤ r → ∀ w : E4, ‖w‖ = 1 → w 0 = 0 → ∀ Pr : T.U.smooth → T.U.smooth → ℂ,
    (∃ f g : ℕ → Test, ShrinksTo ((s / 2) • w) f ∧ ShrinksTo (-((s / 2) • w)) g ∧
      ∀ E, 0 ≤ E → ∀ x y : T.U.smooth, (x : T.H) ∈ T.U.low E → (y : T.H) ∈ T.U.low E →
        Tendsto (fun j => ⟪(x : T.H), (T.field V (f j) (T.field W (g j) y) : T.H)⟫_ℂ) atTop (𝓝 (Pr x y))) →
    ∃ R : T.H →L[ℂ] T.H, ‖R‖ ≤ C * s ^ δ ∧ ∀ E, 0 ≤ E → ∀ x y : T.U.smooth,
      (x : T.H) ∈ T.U.low E → (y : T.H) ∈ T.U.low E →
        Pr x y = S.cAt V W s w * ⟪(x : T.H), (y : T.H)⟫_ℂ + ⟪(x : T.H), T.block E (S.dAt V W s w) y⟫_ℂ +
          ⟪(T.U.energy N x : T.H), R (T.U.energy N y : T.H)⟫_ℂ

end GoT
