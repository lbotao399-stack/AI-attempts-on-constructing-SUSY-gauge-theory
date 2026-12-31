import BoundaryWords.UniformCost

/-! Uniform normalized bounds for every admissible observable. The coefficients may depend on the links. The two mass evaluations use the same observable. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N b l c j : ℕ} {M : ℕ → ℝ}
open LatticeGap.Xi
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
variable {P : Raw} {F : ℕ → ℝ}

def OnInterval (tr : Trajectory) (N b : ℕ) (f : ℝ → ℂ) : Prop :=
  (∀ t, 0 ≤ t → t ≤ tr.a N^b → ‖f t‖ ≤ scale tr N^b) ∧
  ∀ t s, 0 ≤ t → t ≤ tr.a N^b → 0 ≤ s → s ≤ tr.a N^b →
    ‖f t - f s‖ ≤ scale tr N^b * |t-s|

theorem Reference.interval (q : Reference tr i M) (v : Grows tr F) :
    ∃ b : ℕ, ∀ᶠ N in atTop, ∀ A : Config (tr.size i N) → Obs (tr.size i N),
      A ∈ Good (tr.size i N) → (∀ U, weighted (M N) (A U) ≤ F N) →
      OnInterval tr N b (fun m => expect (tr.β i N) m A) := by
  obtain ⟨b,t⟩ := q.control v
  refine ⟨b,?_⟩
  filter_upwards [t,q.mass] with N e z
  intro A g w
  have he := (tr.lattice i N).even
  have h := denominatorA_nz tr i N
  refine ⟨fun t a d =>
    (segment_expect he g z.1 z.2 a (d.trans e.1) _ h w).trans e.2.1,?_⟩
  intro t s a d f y
  apply (segment_expect_lip he g z.1 z.2 a (d.trans e.1) f (y.trans e.1) _ h w).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right e.2.2 (abs_nonneg (t-s)))
  unfold slope referenceRatio stepCost
  change (‖denominator (n:=tr.size i N) (tr.β i N) (M N)‖ / ‖denominatorA tr i N‖ *
    F N * (1 + ‖denominator (n:=tr.size i N) (tr.β i N) (M N)‖ / ‖denominatorA tr i N‖)) *
      ((pairCount (tr.size i N):ℝ) * (|t-s| / M N)) ≤ _
  exact le_of_eq (by ring)

#print axioms BoundaryWords.OnInterval
#print axioms BoundaryWords.Reference.interval

end BoundaryWords
end
