import GoT.Core
import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

/-- **N3.** The generator of a dotted torus acts on all labels at once and is trivial on the cohomology of `Q_1`.
Labels that act as numbers are divided out by the premise `Static (δ 0 y)`.
Depends: `AdjointAlgebra`, `RotationCovariance`, `StaticField`, `VacuumValue`, `LabelAlgebra` (proved).
SYM: `rotation_trivial`, `rot_poly`, `rot_dim`, `dim_mono`, `star_dim`, `vacuum_norm`, `dim_finite`, `dim_top`, `field_injective`.
Source: OA Ring, Theorem 1 (a). Row 7 (`PointRotation`), also `LeftCurrent.commute`. -/
def Ward.RotationAct : Prop := ∀ T : Theory, Core T → ∃ act : Module.End ℂ T.L,
  (∀ (g : ℝ → SL2), (∀ t, (g t).1 = !![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-t / 2) : ℂ)]) →
    ∀ V (ℓ : T.L →ₗ[ℂ] ℂ), HasDerivAt (fun t => ℓ (T.rot (1, g t) V)) (ℓ (act V)) 0) ∧
  (∀ n, ∀ V ∈ T.dim n, act V ∈ T.dim n) ∧ (∀ V, T.Static V → act V = 0) ∧
  (∀ α V, act (T.δ α V) = T.δ α (act V)) ∧ (∀ A V, act (T.rot (A, 1) V) = T.rot (A, 1) (act V)) ∧
  ∀ y, T.Static (T.δ 0 y) → ∃ x, T.δ 0 x = act y

end GoT
