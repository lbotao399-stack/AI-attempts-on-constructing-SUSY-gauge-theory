import GoT.Lib.Block
import WardDag.Model

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

open Ward

/-- **T12 (new), the dictionary for two-point products.** Upstream's two-point product at time zero is a limit of our
smeared products, its point field is our block, and its restored operators are ours between energy powers.
Depends: `PointBlocks`, `EnergyDense` (proved), upstream `FieldApprox.pair_limit`, `ContinuumSector.pointApprox`,
`MultipletChart.label_growth`, `local_kernel`. Used by T9, T10. -/
def Ward.PairDictionary : Prop := ∀ T : Theory, Core T → ∀ M : Model T,
  (∀ x y : XuGap.Spatial, x ≠ y → ∀ r : ℝ, 0 < r → ∃ f g : ℕ → Test,
    ShrinksTo (r • XuGap.spaceVector x) f ∧ ShrinksTo (r • XuGap.spaceVector y) g ∧
    ∀ (V W : T.L) (E : ℝ), 0 ≤ E → ∀ v w : T.U.smooth, (v : T.H) ∈ T.U.low E → (w : T.H) ∈ T.U.low E →
      Tendsto (fun j => ⟪(v : T.H), (T.field V (f j) (T.field W (g j) w) : T.H)⟫_ℂ) atTop
        (𝓝 ⟪(v : T.H), M.C.linePair XuGap.physicalUnit x y (lab T V 0) (lab T W 0) r E w⟫_ℂ)) ∧
  (∀ (V : T.L) (z : ℂ) (E : ℝ), 0 < E → M.C.full (lab T V z) E = T.block E V + z • M.J.cut E) ∧
  (∀ V : T.L, ∃ (N : ℕ) (O : T.H →L[ℂ] T.H), ∀ E, 0 < E → T.block E V = M.J.restore N O E) ∧
  ∀ (N : ℕ) (R : T.H →L[ℂ] T.H) (E : ℝ), 0 < E → ∀ v w : T.U.smooth,
    (v : T.H) ∈ T.U.low E → (w : T.H) ∈ T.U.low E →
      ⟪(v : T.H), M.J.restore N R E w⟫_ℂ = ⟪(T.U.energy N v : T.H), R (T.U.energy N w : T.H)⟫_ℂ

end GoT
