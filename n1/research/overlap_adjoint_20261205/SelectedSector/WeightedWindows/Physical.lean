import WeightedWindows.Coordinates

/-! Use the literal periodic midpoint windows. No shell bound, locality margin, discrepancy estimate or direction relocation remains as an independent hypothesis. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

open WindowJets Matrix
open ColumnWeights (Precision project)
open ActualFiniteSU2OverlapU01
open ActualPhysicalWindowResidual851
open AxialCopies (center)
open PhysicalWindows (Coordinate distance roster)
open LocalRows (tau)
open SourceWeights (moment)
open Filter Topology

variable {l m : ℕ} [NeZero l] [NeZero m] {p N : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : ActualNativeFaceSelectorBall851.Site m} {u : E}
    {t D T P ρ μ M r : ℝ}
    {U : E → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {j : E → Coordinate (l*m) → ℝ} {L : Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    (h : Precision N u t D (fun z => tau p o (project z)) (distance l m (center l)) ρ μ M P T U j L)
    (pos : ∀ w, (U w).PosDef) (hr : PhysicalWindows.radius l ρ μ M ≤ r)

def windowRate (ρ μ M P : ℝ) := PhysicalWindows.decay ρ μ M P / 4

def shell (l : ℕ) (ρ μ M P : ℝ) :=
  PhysicalWindows.total l (exponent ρ μ M P - 2*PhysicalWindows.decay ρ μ M P)

def Results (N p : ℕ) (o : ActualNativeFaceSelectorBall851.Site m) (u : E)
    (t D ρ μ M P T r : ℝ) (hr : 0 ≤ r)
    (U : E → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
    (j : E → Coordinate (l*m) → ℝ) : Prop :=
  let σ := windowRate ρ μ M P
  let C := moment σ (p*N)
  Estimates N u t D (fun z => tau p o (project z)) (distance l m (center l)) σ (r/25)
    M P T C (budget N ρ μ M P (shell l ρ μ M P) C)
    (WindowJets.ceiling (PhysicalWindows.decay ρ μ M M) (r/25) M
      (PhysicalWindows.absolute l ρ μ M)) U j (roster l m r hr)

include h pos hr in
theorem physical :
    Results N p o u t D ρ μ M P T r (by linarith [PhysicalWindows.threshold_le hr]) U j := by
  have a := PhysicalWindows.threshold_le hr
  have b := PhysicalWindows.locality l m (center l) h.decay h.floor h.high h.price.cost a
  have c := PhysicalWindows.locality l m (center l) h.decay h.floor h.high
    (h.floor.trans h.high).le a
  have g : Spectral (distance l m (center l)) ρ μ M M :=
    ⟨h.geometry,h.decay,h.floor,h.high,(h.floor.trans h.high).le⟩
  have ok := PhysicalWindows.margin g hr
  have hs : 0 < windowRate ρ μ M P := div_pos b.pos (by norm_num)
  have e : 4*windowRate ρ μ M P = PhysicalWindows.decay ρ μ M P := by unfold windowRate; ring
  have loc : Locality (roster l m r (by linarith)) (distance l m (center l))
      ρ μ M P (4*windowRate ρ μ M P) (r/25) (shell l ρ μ M P) := by
    rw [e]
    exact b
  exact estimates h pos _ loc (physical_travel (l := l) hs N p o)
    (SourceWeights.moment_nn hs _) c ok

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.windowRate
#print axioms XuGap.WeightedWindows.shell
#print axioms XuGap.WeightedWindows.Results
#print axioms XuGap.WeightedWindows.physical
