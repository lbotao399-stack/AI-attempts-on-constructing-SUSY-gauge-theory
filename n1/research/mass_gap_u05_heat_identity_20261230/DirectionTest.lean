import ThermalWords.OneDirection

/-! A cutoff test using only the sign of a scalar response along each trial direction. Comparison parameters may depend on that direction. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open scoped ComplexOrder
variable {d : ℕ} {r : ℝ}

def DirectionTest (D : Notes tr) (i : ℕ) (μ : Fin 4) (W : Fin k → Word) : Prop :=
  ∀ c : Fin k → ℂ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ᶠ N in atTop,
    ∃ (β' u : ℝ) (d : ℕ), 0 ≤ β' ∧ 0 ≤ u ∧ covers D i N μ W r u d ∧
      upperTest (responseGrid D i N μ W β' u d) c r

theorem covered_form (hn : EvenBox (tr.size i N)) (h : covers D i N μ W r u d)
    (hr : 0 < r) (h1 : r ≤ 1) (hg : Gram (meanGrid D i N μ W β' u))
    (c : Fin k → ℂ) (v : upperTest (responseGrid D i N μ W β' u d) c r) :
    CloseForm (shiftMatrix D i N μ W) c ((price c+2)*r) := by
  obtain ⟨a,ha,he⟩ := vacuumRatio_real hn β' u d
  have j := vacuumRatio_near hn β' hr h.1
  rw [he,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at j
  have k : a ≤ 2 := by linarith [le_abs_self (a-1)]
  refine close_above hg ha.le k ?_ c v
  intro x y
  rw [← he]
  exact grid_error hn h hr β' x y

theorem DirectionTest.shifted (h : DirectionTest D i μ W) (p : NumberData D z)
    (hd : 0 < δ) (hw : ∀ j, Strict tr i μ δ D.G (W j))
    (c : Fin k → ℂ) (hr : 0 < r) (h1 : r ≤ 1) :
    ∀ᶠ N in atTop, CloseForm (shiftMatrix D i N μ W) c ((price c+2)*r) := by
  filter_upwards [boxes tr i,h c r hr h1,mean_positive p hd hw] with N hn hv hp
  obtain ⟨β',u,d,hb,hu,q,v⟩ := hv
  exact covered_form hn q hr h1 ((gram_iff _).mpr (hp β' hb u hu)) c v

#print axioms ThermalWords.DirectionTest
#print axioms ThermalWords.covered_form
#print axioms ThermalWords.DirectionTest.shifted

end ThermalWords
end
