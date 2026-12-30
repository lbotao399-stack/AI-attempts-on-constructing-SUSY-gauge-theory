import SeaFrames.Event

/-! At a chiral diagonal the value of the original word is the negative of the whole budget. The two-valued path coordinate reads this full cost after the change of root. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFrames

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)

include hs in
theorem chiral_word {σ : ℝ} (hc : Chiral s f σ) :
    physical s f f = -(budget s f : ℂ) := by
  have e : observed s f (pairedFamily s f) (fun _ => (-1:ℂ)) =
      fun U => (densityTV s f (spinFamily s f) U : ℂ) := by
    funext U
    rw [← charge_density hs]
    simp only [observed, SeaSpectator.packet, same_sign hs hc, neg_one_mul, ← neg_mul,
      SeaRecords.signed_atom hs hc, Complex.ofReal_sum]
  have a : value s f (pairedFamily s f) (fun _ => (-1:ℂ)) =
      (readTV s f (spinFamily s f) : ℂ) := by
    rw [value, e, integral_complex_ofReal, readTV, Complex.ofReal_div]
  rw [value_const hs, neg_one_mul, spin_tv hs hc] at a
  exact neg_eq_iff_eq_neg.mp a

include hs in
theorem event_exact {σ : ℝ} (hne : x ≠ y) (hf : Controlled s f A)
    (fi : Rooted (x,a) f) (hc : Chiral s f σ) :
    value s f (pairedFamily s (reroot p a b f)) (positiveHalf (signTag p a b)) =
      -(budget s f : ℂ) / 2 := by
  rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0), mul_comm, half_read hs p a b hne hf hf fi fi,
    chiral_word hs hc]

#print axioms XuGap.SeaFrames.chiral_word
#print axioms XuGap.SeaFrames.event_exact

end XuGap.SeaFrames
