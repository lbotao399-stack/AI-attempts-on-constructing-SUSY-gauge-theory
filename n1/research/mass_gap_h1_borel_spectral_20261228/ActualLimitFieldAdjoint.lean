import XuGap.ActualLimitFieldBlocks

/-! Exact adjoint relation on the algebraic finite-band field core. -/
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℕ → H →L[ℂ] H} (B : ActualLimitBlocks P)
  (hn : ∀ {m k}, m ≤ k → P k * P m = P m)

theorem ActualLimitBlocks.core_adjoint (C : ActualLimitBlocks P)
    (x y : actualFixedBandCore P hn)
    (hcompat : ∀ m l, P m x = x → P l y = y →
      ∀ᶠ n in atTop, ⟪B.op n m x,(y:H)⟫_ℂ = ⟪(x:H),C.op n l y⟫_ℂ) :
    ⟪B.coreMap hn x,(y:H)⟫_ℂ = ⟪(x:H),C.coreMap hn y⟫_ℂ := by
  obtain ⟨m,hm⟩ := x.property
  obtain ⟨l,hl⟩ := y.property
  have hB := (B.core_tendsto hn x m hm).inner (𝕜 := ℂ)
    (tendsto_const_nhds (x := (y:H)))
  have hC := (tendsto_const_nhds (x := (x:H))).inner (𝕜 := ℂ)
    (C.core_tendsto hn y l hl)
  exact tendsto_nhds_unique (hB.congr' (hcompat m l hm hl)) hC

#print axioms XuGap.ActualLimitBlocks.core_adjoint
end XuGap
