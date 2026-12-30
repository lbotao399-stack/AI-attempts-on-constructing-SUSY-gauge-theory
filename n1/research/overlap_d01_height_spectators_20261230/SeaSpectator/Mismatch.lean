import SeaSpectator.Loss

/-! A sum over distinct heights after grouping repeated modes. Only heights with nonzero ordered coefficient constrain the spectator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSpectator

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}

def mismatch (s : ActualU1ResidualStage) (f w : Family s) (q : Spectator s) (U : Field s) :=
  ∑ c ∈ support s U, loss (q (U,c)) (chargeAt s f w U c)

variable {q : Spectator s}

include hs in
theorem mismatch_eq (f w : Family s) (q : Spectator s) (U : Field s) :
    mismatch s f w q U = 2 * (densityTV s f w U - (observed s f w q U).re) := by
  rw [← charge_density hs]
  simp only [mismatch,observed,packet,loss_eq,Complex.re_sum,← Finset.sum_sub_distrib,
    Finset.mul_sum]

include hs in
theorem term_nonneg (hb : boundedOn s 1 q) (f w : Family s) (U : Field s)
    (c : ℝ) (hc : c ∈ support s U) : 0 ≤ loss (q (U,c)) (chargeAt s f w U c) := by
  by_cases he : chargeAt s f w U c = 0
  · simp [loss,he]
  exact loss_nonneg (hb U (atom_active hs he) c hc) _

include hs in
theorem mismatch_nonneg (hb : boundedOn s 1 q) (f w : Family s) :
    0 ≤ mismatch s f w q :=
  fun U => Finset.sum_nonneg (term_nonneg hs hb f w U)

include hs in
theorem match_iff (hb : boundedOn s 1 q) (f w : Family s) (U : Field s) :
    mismatch s f w q U = 0 ↔ ∀ c ∈ support s U, chargeAt s f w U c ≠ 0 →
      q (U,c) = maximizing s f w (U,c) := by
  rw [mismatch,Finset.sum_eq_zero_iff_of_nonneg (term_nonneg hs hb f w U)]
  have ew (c : ℝ) (hc : c ∈ support s U) :
      maximizing s f w (U,c) = phase (chargeAt s f w U c) := by
    simp [maximizing,witness,coefficient,hc]
  constructor
  · intro ht c hc he
    rw [ew c hc]
    exact (loss_zero (hb U (atom_active hs he) c hc) he).mp (ht c hc)
  · intro ht c hc
    by_cases he : chargeAt s f w U c = 0
    · simp [loss,he]
    exact (loss_zero (hb U (atom_active hs he) c hc) he).mpr ((ht c hc he).trans (ew c hc))

#print axioms XuGap.SeaSpectator.mismatch
#print axioms XuGap.SeaSpectator.mismatch_eq
#print axioms XuGap.SeaSpectator.term_nonneg
#print axioms XuGap.SeaSpectator.mismatch_nonneg
#print axioms XuGap.SeaSpectator.match_iff

end XuGap.SeaSpectator
