import BoundaryWords.RelativePolynomial

/-! Combine the approximation to the sharp kernel and the small residual tilt at the initial endpoint. -/
noncomputable section
namespace BoundaryWords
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
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open XuGap.ActualU1SourceWellDefinedU01
variable {m β' : ℝ}

theorem factor_pair (hn : EvenBox n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ u) (hd : deep u d) (z : narrow n m u) (β' : ℝ) :
    ‖factor β β' u d U - 1‖ ≤ 10 * pairError n m u ∧ ‖factor β β' u d U‖ ≤ 2 := by
  have v := factor_error hn h a hd (narrow_small z p b) β'
  have g := pairError_floor n p b u
  have e : ‖factor β β' u d U - 1‖ ≤ 10 * pairError n m u := by linarith
  have q := norm_sub_norm_le (factor β β' u d U) 1
  rw [norm_one] at q
  unfold narrow at z
  exact ⟨e,by linarith⟩

theorem tilted_error {c x y : ℂ} {H r : ℝ} (nn : 0 ≤ H) (p : 0 ≤ r)
    (e : ‖c-1‖ ≤ 10*r ∧ ‖c‖ ≤ 2)
    (s : ‖y‖ ≤ H) (t : ‖x-y‖ ≤ H * (2*r)) :
    ‖x*c-y‖ ≤ H * (14*r) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (y*c) _).trans
  rw [← sub_mul,← mul_sub_one,norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul t e.2 (norm_nonneg _) (by positivity))
    (mul_le_mul s e.1 (norm_nonneg _) nn)).trans_eq (by ring)

theorem tilted_env (hn : EvenBox n) (h : gaugeDensity β U ≠ 0)
    (p : 0 < m) (b : m ≤ 1) (a : 0 ≤ u) (hd : deep u d) (z : narrow n m u)
    (β' : ℝ) (P : Config n → Obs n) :
    ‖nearby β β' u d P U - sharpValue P 0 U‖ ≤ envelope U m (P U) * (14 * pairError n m u) := by
  have he : Even n := ⟨n/2,by have := hn.twice; omega⟩
  rw [nearby,sharp_eq,softValue,withMass,massive]
  simp only [Complex.ofReal_zero,zero_smul,sub_zero,Complex.ofReal_one,one_smul,zero_add]
  exact tilted_error (envelope_nn _ _ _) (pairError_nn _ p _) (factor_pair hn h p b a hd z β')
    (sharp_env he h p b _) (gap_env he h p b a z _)

#print axioms BoundaryWords.factor_pair
#print axioms BoundaryWords.tilted_error
#print axioms BoundaryWords.tilted_env

end BoundaryWords
end
