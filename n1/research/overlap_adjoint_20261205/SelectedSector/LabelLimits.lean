import SelectedSector.LiteralLabel

/-! Identify both approximations at the physical unit. The shrinkage
parameter is shared even between the pair and the subtracted field.
No exchange of a point limit and an energy supremum is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {F : ContinuumFields S.resolution (Bool × W)}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
    (N : Laws J Z.fields)

variable {σ : ℝ} (hσ : 0 < σ)

theorem Laws.origin_limit (u : N.Space Z) (n : ℕ) :
    Tendsto (fun j => (originProbe Z.fields (N.equiv Z u) hσ j).corner
      physicalUnit (1+(n:ℝ))) atTop (𝓝 ((N.chart Z).full u (1+(n:ℝ)))) := by
  have hp (p : Bool) : Tendsto (fun j =>
      (Z.fields.smear (p,N.equiv Z u) (spacetimeBump (shortBump hσ j))).corner
        physicalUnit (1+(n:ℝ))) atTop (𝓝 ((N.chart Z).part p (1+(n:ℝ)) u)) := by
    have h := (Z.pointApprox ((N.chart Z).label p u) physicalUnit hσ).limit n
    simp only [ContinuumSector.pointApprox,ContinuumSector.pointSlice,
      physicalUnit,inv_one,one_mul,mul_one] at h
    apply h.congr'
    exact Eventually.of_forall fun j =>
      same_corner (N.complex_label p u _ (spacetimeBump_compact (shortBump hσ j))) _
  rw [MultipletChart.split]
  simp only [originProbe,CoreField.corner_plus,Pi.add_apply]
  exact (hp false).add (hp true)

theorem Laws.ordered_limit (t : Translates S Z.fields) (u v : N.Space Z)
    (x y : Spatial) (r : ℝ) (φ : ContDiffBump (0:ℝ))
    (hs : 6*(σ+φ.rOut) < ‖r • y - r • x‖) (n : ℕ) :
    Tendsto (fun j => (orderedProbe Z.fields (N.equiv Z u) (N.equiv Z v)
      (r • x) (r • y) hσ j).corner physicalUnit (1+(n:ℝ))) atTop
        (𝓝 ((N.chart Z).linePair physicalUnit x y u v r (1+(n:ℝ)))) := by
  apply ((EnergyPair.sample_together (N.chart Z) u v r hσ hs).2 (1+(n:ℝ))).congr'
  filter_upwards with j
  apply same_corner
  simp only [EnergyPair.together,orderedProbe,CoreField.plus,N.pair_label t]

#print axioms XuGap.SelectedSector.Laws.origin_limit
#print axioms XuGap.SelectedSector.Laws.ordered_limit
end XuGap.SelectedSector
