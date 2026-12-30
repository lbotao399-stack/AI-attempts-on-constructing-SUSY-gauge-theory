import GoT.Lib.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology

namespace GoT

/-- Averages of translates over growing regions of any fixed shape converge to the vacuum component.
The shape may avoid the light cone. [MG Uniform separation §1, zero transfer] -/
def Stmt.VacuumMean : Prop := ∀ T : Theory, Core T → ∀ f : Test, ∫ x, f x = 1 → ∀ v : T.H,
  Tendsto (fun R : ℝ => ∫ x, f x • T.U.trans (R • x) v) atTop (𝓝 (⟪(T.Ω : T.H), v⟫_ℂ • (T.Ω : T.H)))

end GoT
