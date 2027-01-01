import GoT.Core
import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N5.** The coefficients at `± s w / 2`, for all directions `w` on `S³` and with their constants: they do not
depend on the expansion, and charges and centre derivatives obey the product rule, up to a power of `s`.
Stronger than the proved `ExpansionCompatible`, which has time zero only and does not see constants.
Depends: `ExpansionCompatible`, `VacuumValue`, `StaticField`, `RotationCovariance` (proved). SYM: `expansion`
(`covariant`, `remainder` between vacuum vectors), `charge_vacuum`, `charge_star`, `vacuum_trans`, `dim_mono`, `rot_dim`.
Source: MG Descent §2, before and after (5). Used by N8, N9, N10. -/
def Ward.RadialRules : Prop := ∀ T : Theory, Core T → ∀ (n m N M : ℕ) (S : T.ShortDistance N M),
  n + 2 ≤ N → m + 2 ≤ M → ∀ V ∈ T.dim n, ∀ W ∈ T.dim m,
  (∀ S' : T.ShortDistance n m, T.Small (fun s w => S.cAt V W s w - S'.cAt V W s w)
    fun s w => S.dAt V W s w - S'.dAt V W s w) ∧
  (∀ α, T.Small (fun s w => -S.cAt (T.δ α V) W s w - S.cAt (T.par V) (T.δ α W) s w)
      (fun s w => T.δ α (S.dAt V W s w) - S.dAt (T.δ α V) W s w - S.dAt (T.par V) (T.δ α W) s w) ∧
    T.Small (fun s w => -S.cAt (T.δb α V) W s w - S.cAt (T.par V) (T.δb α W) s w)
      fun s w => T.δb α (S.dAt V W s w) - S.dAt (T.δb α V) W s w - S.dAt (T.par V) (T.δb α W) s w) ∧
  ∀ μ, T.Small (fun s w => -S.cAt (T.der μ V) W s w - S.cAt V (T.der μ W) s w)
    fun s w => T.der μ (S.dAt V W s w) - S.dAt (T.der μ V) W s w - S.dAt V (T.der μ W) s w

end GoT
