import LinkVolume.Diverging

/-! The intermediate-order test is unchanged by a uniform additive error of one on the unscaled complex moments. No lower bound on an individual moment is required. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01
variable {ρ : ℝ} {g : Geometry}
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}
variable {f : ℕ → ℕ}

theorem absorb_one {x y : ℂ} {q : ℝ} (a : 2 ≤ q) (h : 0 < j) (e : ‖x-y‖ ≤ 1)
    (u : y.re ≤ (j.factorial:ℝ)*(q^b)^j) :
    x.re ≤ (j.factorial:ℝ)*(q^(b+1))^j := by
  have g : 1 ≤ q := by linarith
  have d : 1 ≤ (j.factorial:ℝ)*(q^b)^j :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos j)
      (one_le_pow₀ (one_le_pow₀ g))
  have v : 2 ≤ q^j := a.trans (by simpa only [pow_one] using pow_le_pow_right₀ g (show 1 ≤ j from h))
  have m := mul_le_mul_of_nonneg_left v (by linarith :
    0 ≤ (j.factorial:ℝ)*(q^b)^j)
  have t := (Complex.re_le_norm _).trans e
  rw [Complex.sub_re] at t
  rw [pow_succ,mul_pow,← mul_assoc]
  linarith

theorem MomentTest.transport {F G : ℕ → ℕ → ℂ} (a : MomentTest tr i F)
    (e : ∀ᶠ N in atTop, ∀ j ≤ pairCount (tr.size i N), ‖G N j - F N j‖ ≤ 1) :
    MomentTest tr i G := by
  intro f t
  obtain ⟨b,h⟩ := a f t
  refine ⟨b+1,?_⟩
  filter_upwards [h,e,raw_small t.2,scale_ge tr 2] with N u p r w
  exact absorb_one w (by positivity) (p _ r.le) u

theorem unit_error {F G : ℕ → ℕ → ℂ}
    (e : ∀ᶠ N in atTop, ∀ j ≤ pairCount (tr.size i N), ‖G N j - F N j‖ ≤ 1) :
    MomentTest tr i G ↔ MomentTest tr i F := by
  refine ⟨fun h => h.transport ?_,fun h => h.transport e⟩
  filter_upwards [e] with N a
  exact fun j q => (norm_sub_rev _ _).le.trans (a j q)

#print axioms LinkVolume.absorb_one
#print axioms LinkVolume.MomentTest.transport
#print axioms LinkVolume.unit_error

end LinkVolume
end
