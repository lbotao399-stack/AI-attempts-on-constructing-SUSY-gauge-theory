import SelectedSector.SignedProbes

/-! One contraction per full subtracted operator. The order, rate
and amplitude were chosen before all integer energy windows.
Only the approximating subsequence may depend on that window. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open scoped CompactlySupported
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : JointSpectrum H} {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    {C : ActualRNClosureSpectrum S B v r hMem}
open NativeSchwartz
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {F : ContinuumFields S.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 S}
    {U : Raw C.spectrum W L}
    {hGen : IsTranslationGenerator S 0 (F.susy.P 0)}
    (h : Links C U M hGen)
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector C.spectrum L (Bool × W)}
    (N : Laws J Z.fields) (e : Z.fields = U.fields)

variable {x : Spatial} {A : EnergyPair.Probes S} {w : ℝ → N.Space Z}
    {D : ℝ → ℝ → K →L[ℂ] K}

include h e in
theorem Links.tail
    (a : ∀ l σ (hσ : 0 < σ) (φ : ContDiffBump (0:ℝ)),
      6*(σ+φ.rOut) < ‖Real.exp l • (-x) - Real.exp l • x‖ →
        Tracks C (A l σ hσ) (fun c => D c l))
    (g : CommonEstimate F x A (fun t => N.equiv Z (w t))) :
    CutRemainder (N.chart Z) D w := by
  obtain ⟨m,b,δ,hδ,t₀⟩ := g
  refine ⟨m,b,δ,hδ,t₀.mono fun t ht => ?_⟩
  obtain ⟨σ,hσ,φ,hs,hb⟩ := ht
  have k := (a (-t) σ hσ φ hs).minus (h.origin_track N e hσ (w t))
  exact fun n => k.lower h.cut m n _ (hb n)

include h e in
theorem Links.gradient (u z : N.Space Z)
    (g : CommonEstimate F x (gradientProbe F x (N.equiv Z u) (N.equiv Z z))
      (fun t => N.equiv Z (w t))) :
    CutRemainder (N.chart Z) ((N.chart Z).logN x u z) w := by
  refine h.tail N e ?_ g
  intro l σ hσ φ hs
  exact ((h.ordered_track N e hσ z u x (-x) _ hs).minus
    (h.ordered_track N e hσ u z x (-x) _ hs)).scale (Real.exp l)

include h e in
theorem Links.current (u a : N.Space Z)
    (g : CommonEstimate F x (currentProbe F x (N.equiv Z u) (N.equiv Z a))
      (fun t => N.equiv Z (w t))) :
    CutRemainder (N.chart Z) ((N.chart Z).logCurrent x u a) w := by
  refine h.tail N e ?_ g
  intro l σ hσ φ hs
  exact (h.ordered_track N e hσ a u x (-x) _ hs).plus
    (h.ordered_track N e hσ u a x (-x) _ hs)

include h e in
theorem Links.curl (u a z b : N.Space Z)
    (g : CommonEstimate F x (curlProbe F x (N.equiv Z u) (N.equiv Z a)
      (N.equiv Z z) (N.equiv Z b)) (fun t => N.equiv Z (w t))) :
    CutRemainder (N.chart Z) ((N.chart Z).logM x u a z b) w := by
  refine h.tail N e ?_ g
  intro l σ hσ φ hs
  have f (p q : N.Space Z) := h.ordered_track N e hσ p q x (-x) _ hs
  exact (((f b u).minus (f u b)).plus ((f z a).plus (f a z))).scale (Real.exp l)

#print axioms XuGap.SelectedSector.Links.tail
#print axioms XuGap.SelectedSector.Links.gradient
#print axioms XuGap.SelectedSector.Links.current
#print axioms XuGap.SelectedSector.Links.curl
end XuGap.SelectedSector
