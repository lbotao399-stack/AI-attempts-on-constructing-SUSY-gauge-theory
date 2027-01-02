import RatioDerivatives.Windows

/-! The same local representatives work for all sufficiently large physical windows. Neither the decay nor the rate depends on the residual length. -/
namespace XuGap.RatioDerivatives
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ColumnWeights (project)
open PhysicalWindows (Coordinate cell distance roster radius)
open LocalRows (tau)
open SourceWeights (moment)
open WeightedWindows (windowRate shell budget)
open OrderedLinks (Actual ordered slots evaluate regular successive)
open WickJets (priced)
open Matrix Filter Topology
open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open RatioSupport (uniform separation start)
open scoped ContDiff
variable {m l n N P : ℕ} [NeZero l] [NeZero m]
    {o : ActualNativeFaceSelectorBall851.Site m}
    {g g₀ c t D W ρ μ M B T R K : ℝ} {β : ℂ}
    {Y : Config m → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ}
    {a : Config m → Coordinate (l*m) → ℝ}
    {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}

def width (l N P : ℕ) (ρ μ M B : ℝ) :=
  let σ := windowRate ρ μ M B
  let C := moment σ (P*N)
  extra N (moment (σ/2) (P*N)) B (budget N ρ μ M B (shell l ρ μ M B) C) C

theorem physical (u : Actual l m N P o t D ρ μ M B T
    (Y ∘ ordered (slots h) V t) (a ∘ ordered (slots h) V t)) :
    0 < windowRate ρ μ M B / 2 ∧ 0 ≤ rate N D ∧
    ∃ (U : (Fin n → ℝ) → Matrix (Coordinate (l*m)) (Coordinate (l*m)) ℝ)
      (j : (Fin n → ℝ) → Coordinate (l*m) → ℝ),
      U =ᶠ[𝓝 0] (Y ∘ ordered (slots h) V t) ∧
      j =ᶠ[𝓝 0] (a ∘ ordered (slots h) V t) ∧
      ∀ R, ∀ hr : radius l ρ μ M ≤ R,
        Inputs N 0 t (rate N D) (fun i => tau P o (project i)) (distance l m (AxialCopies.center l))
          (windowRate ρ μ M B / 2) R (B+1) (width l N P ρ μ M B) T U j
          (roster l m R (by linarith [PhysicalWindows.threshold_le hr])) := by
  obtain ⟨_,U,j,e,g,pos,p⟩ := u
  have hs := (WeightedWindows.physical p pos (le_refl (radius l ρ μ M))).decay
  have hd := p.rate
  refine ⟨half_pos hs,by unfold rate; positivity,U,j,e,g,?_⟩
  intro R hr
  have q := WeightedWindows.physical p pos hr
  have le : windowRate ρ μ M B / 2 ≤ ρ := by
    unfold windowRate PhysicalWindows.decay
    linarith only [min_le_left ρ (WindowJets.exponent ρ μ M B),p.decay]
  exact windows p q (by linarith [PhysicalWindows.threshold_le hr]) le
    (WeightedWindows.physical_travel (l:=l) (half_pos hs) N P o)
    (SourceWeights.moment_nn (half_pos hs) _)

theorem origin (P : ℕ) (i : Coordinate (l*m)) :
    tau P (cell l m (AxialCopies.center l) i) (project i) = 1 := by
  rw [show cell l m (AxialCopies.center l) i = anchor (project i) from (AxialCopies.cell_at _).symm]
  exact OrderedLinks.at_center _ _

end
end XuGap.RatioDerivatives
#print axioms XuGap.RatioDerivatives.width
#print axioms XuGap.RatioDerivatives.physical
#print axioms XuGap.RatioDerivatives.origin
