import WindowJets.Transfer

/-! Physical inputs to the comparison. Only the centered affine rows, full gap, window geometry and the copied background are tested. The constants for the held chart are outputs. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
open Matrix Filter Topology WickJets HeldChart ActualFiniteSU2OverlapU01
open scoped Matrix.Norms.Operator
variable {G I F X E : Type} [Fintype G] [Fintype I] [Fintype F] [Fintype X]
    [DecidableEq G] [DecidableEq I] [DecidableEq X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℕ} {u : E}
    {V : E → Rows G F} {W : Windows I G} {order : X × Fin 3 ≃ I}
    {links : E → X → SU2} {t y g R Kc : ℝ} {β : ℂ}


structure Native (K : ℕ) (u : E) (W : Windows I G) (V : E → Rows G F)
    (links : E → X → SU2) (t y g R Kc : ℝ) (β : ℂ) where
  O : NativeWindowRoster G
  d : G → G → ℝ
  a : F → G
  J : F → G → ℝ
  ρ : ℝ
  σ : ℝ
  r : ℝ
  m : ℝ
  H : ℝ
  N : ℝ
  T : ℝ
  Q : ℝ
  D : ℝ
  B : ℝ
  same : ∀ i, O.patch (W.loc i) = W.patch i
  metric : Geometry d
  exponential : 0 < ρ
  gap : 0 < m
  strict : m < 1+N*H
  prices : Prices d ρ a J H N
  rows : RowsAt K u t D V J T
  lower : (fullSelectedGram W (V u)-m•(1 : Matrix G G ℝ)).PosSemidef
  locality : Locality O d ρ m (1+N*H) (1+N*H) σ r Q
  margin : discrepancy σ r (1+N*H) (mass ρ m (1+N*H) (1+N*H) Q) ≤ 1/(2*(1+N*H))
  width : y/β.re*ceiling σ r (1+N*H) (mass ρ m (1+N*H) (1+N*H) Q) ≤ Kc
  comparison : 0 < y
  small : 0 < t
  scale : t ≤ g*R
  nn : 0 ≤ B
  continuous : ∀ j, ContinuousAt (fun w => links w j) u
  move : ∀ᶠ w in 𝓝 u, ∀ j, speed K w t B (fun x => fundamental (links x j))

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.Native
