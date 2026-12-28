import XuGap.BoostClock

/-!
# Translation of all outgoing energy pieces before summation

D b is the operator compressed at scaled energy b. An incoming
energy at most one and outgoing interval j only use D (1+j).
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) {Ω : H}

variable (e : GapScale) (D : ℝ → H →L[ℂ] H)

omit [CompleteSpace H] in
theorem JointSpectrum.wave_on_right (j : ℕ) (t : ℝ) (x : Spatial) :
    S.sliceWave e j t x * S.sliceWave e j 0 0 = S.sliceWave e j t x := by
  rw [← S.rescale_band]
  have hc : Commute (S.sliceWave e j t x) ((S.rescale e).resolution.band j) :=
    S.borel_commute (scaledSymbol_bounded e j t x) ((slice_bounded j).rescale e)
  exact hc.eq.trans (S.slice_select e j t x)

def JointSpectrum.spatialSlice (x : Spatial) (j : ℕ) : H →L[ℂ] H :=
  S.sliceWave e j 0 x * D (1+(j:ℝ)) * S.sliceWave e 0 0 (-x)

omit [CompleteSpace H] in
theorem JointSpectrum.spatialSlice_cont (j : ℕ) :
    Continuous (fun x => S.spatialSlice e D x j) :=
  ((S.slice_cont e j 0).mul continuous_const).mul
    ((S.slice_cont e 0 0).comp continuous_neg)

omit [CompleteSpace H] in
theorem JointSpectrum.slice_sandwich (x : Spatial) (j : ℕ) :
    S.sliceWave e j 0 0 * S.spatialSlice e D x j * S.cut e = S.spatialSlice e D x j := by
  have hl := S.slice_select e j 0 x
  rw [S.rescale_band] at hl
  rw [JointSpectrum.spatialSlice,← mul_assoc,← mul_assoc,hl,mul_assoc _ _ (S.cut e),
    ← S.wave_origin,S.wave_on_right]

structure SliceGrowth (D : ℝ → H →L[ℂ] H) (m : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  poly : ∀ j : ℕ, ‖D (1+(j:ℝ))‖ ≤ C * (1+(j:ℝ))^m

variable {D} {m : ℕ} {C : ℝ} (h : SliceGrowth D m C)

omit [CompleteSpace H] in
theorem SliceGrowth.at_position (h : SliceGrowth D m C) (x : Spatial) :
    LiftGrowth (S.cut e) (S.spatialSlice e D x) m C where
  nonneg := h.nonneg
  low := by
    have a := S.slice_sandwich e D x 0
    rwa [S.wave_origin] at a
  poly j := (block_norm _ _ _ (S.slice_contract _ _ _ _) (S.slice_contract _ _ _ _)).trans
    (h.poly j)

theorem JointSpectrum.actual_block (hg : S.cut 0 Ω = Ω) (x : Spatial) (j : ℕ) (t : ℝ) :
    (S.boostCuts hg e).block (S.spatialSlice e D x) j t =
    S.sliceWave e j t x * D (1+(j:ℝ)) * S.sliceWave e 0 (-t) (-x) := by
  change (scaledClock e j).group S t *
    (S.sliceWave e j 0 0 * S.spatialSlice e D x j * S.cut e) *
    (scaledClock e 0).group S (-t) = _
  rw [S.slice_sandwich,S.slice_clock e j t x,S.slice_clock_right e 0 (-t) (-x)]
  simp only [spatialSlice,mul_assoc]

def JointSpectrum.timeColumn (hg : S.cut 0 Ω = Ω) (h : SliceGrowth D m C)
    (f : TimeTest) (x : Spatial) :=
  (S.boostCuts hg e).column (h.at_position S e x) f

theorem JointSpectrum.timeColumn_norm (hg : S.cut 0 Ω = Ω) (h : SliceGrowth D m C)
    (f : TimeTest) (x : Spatial) :
    ‖S.timeColumn e hg h f x‖ ≤ 2 * liftCost C m f :=
  ((S.boostCuts hg e).transfer (h.at_position S e x)).norm f 0

#print axioms XuGap.JointSpectrum.wave_on_right
#print axioms XuGap.JointSpectrum.spatialSlice_cont
#print axioms XuGap.JointSpectrum.slice_sandwich
#print axioms XuGap.SliceGrowth.at_position
#print axioms XuGap.JointSpectrum.actual_block
#print axioms XuGap.JointSpectrum.timeColumn_norm

end XuGap
