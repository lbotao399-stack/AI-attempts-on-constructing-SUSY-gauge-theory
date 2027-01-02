import ExactContacts.ShiftedSource

/-!
# Recovering the physical pair at zero displacement and at every real displacement
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

open scoped ComplexOrder
variable {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test} {i N : ℕ}

theorem real_shift (v : Marked.Profiles X.d f g) (h : 0 < Marked.total X i N f g)
    (β t : ℝ) :
    magneticPair X i N f g (β+(t:ℂ)) = (RealPair X i N f g v (β+t):ℂ) := by
  rw [wilson_pair v h,wilson_real,wilson_real,RealPair,←Complex.ofReal_mul,
    ←Complex.ofReal_div,mul_left_comm _ (Real.exp _)]
  exact congrArg Complex.ofReal (mul_div_mul_left _ _ (Real.exp_pos _).ne')

theorem original_source (v : Marked.Profiles X.d f g) (d : 2*X.d ≤ Q.tr.side i) :
    magneticPair X i N f g (Q.tr.β i N) = X.pair i N f g := by
  have a : magneticNumerator X N f g (Q.tr.β i N) = (Marked.total X i N f g:ℂ) := by
    rw [magneticNumerator,Marked.total,←integral_complex_ofReal]
    apply integral_congr_ae
    refine .of_forall fun U => ?_
    dsimp only
    rw [show complexGauge true (Q.tr.β i N) U = (Magnetic.gaugeDensity (Q.tr.β i N) U:ℂ)
      by simpa [bare] using complex_shift true (Q.tr.β i N) 0 U]
    symm
    exact Complex.ext rfl (Complex.nonneg_iff.mp (density_nonnegative i N v U)).2
  have b := wilson_vacuum (X.lattice N) true (Q.tr.β i N) 0
  rw [←Complex.ofReal_zero,wilson_real,vacuum_Z] at b
  simp only [Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,Real.exp_zero,
    one_mul,add_zero] at b
  rw [magneticPair,a,b,pair_value N (aligned_pair X d) v,Complex.ofReal_div,Complex.ofReal_mul]
  rfl

theorem magnetic_zero (u : f = 0 ∨ g = 0) (z : ℂ) : magneticPair X i N f g z = 0 := by
  rcases u with rfl|rfl <;> simp [magneticPair,magneticNumerator,source,weighted]

end TiltLaw

end ExactContacts.Curvature
