import LinkVolume.SparseIndex

/-! A sequence-by-sequence, one-sided test without a finite-size cap. Its exponent may depend on the sequence. -/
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

def SparseTest (tr : Trajectory) (i : ℕ) : Prop :=
  ∀ f : ℕ → ℕ, Vanishing tr i (fun N => 2^(f N+1)) →
    ∃ b : ℕ, ∀ᶠ N in atTop,
      let j := 2^(f N+1)
      (amplitude (tr.size i N) (tr.β i N) j).re ≤ (j.factorial:ℝ)*(scale tr N^b)^j

theorem thin_moment (a : Dyadic tr i) : SparseTest tr i := by
  obtain ⟨b,e⟩ := a
  intro f p
  refine ⟨b,?_⟩
  filter_upwards [e,raw_index p] with N q u
  simpa only [u.2] using q _ u.1

def capped (tr : Trajectory) (i N k b : ℕ) : Prop :=
  k ≤ (pairCount (tr.size i N)).log2 →
    let j := testOrder (tr.size i N) k
    (amplitude (tr.size i N) (tr.β i N) j).re ≤ (j.factorial:ℝ)*(scale tr N^b)^j

theorem cap_mono (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ k, Monotone (capped tr i N k) := by
  filter_upwards [scale_ge tr 1] with N a
  intro k b d le h q
  exact (h q).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (pow_nonneg (scale_pos tr N).le _) (pow_le_pow_right₀ a le) _) (Nat.cast_nonneg _))

theorem cap_large (tr : Trajectory) (i m : ℕ) :
    ∃ b, ∀ᶠ N in atTop, ∀ k, sites tr i N ≤ m*testOrder (tr.size i N) k →
      capped tr i N k b := by
  refine ⟨19*m,?_⟩
  filter_upwards [extensive_moments tr i m] with N w
  intro k a _
  exact (Complex.re_le_norm _).trans (w _ (min_le_left _ _) a)

#print axioms LinkVolume.SparseTest
#print axioms LinkVolume.thin_moment
#print axioms LinkVolume.capped
#print axioms LinkVolume.cap_mono
#print axioms LinkVolume.cap_large

end LinkVolume
end
