import TargetThinSinglets.Taylor
import TargetThinSinglets.Grid

/-! Subexponential bounds can be transferred through the triangular relation without any uniformity in the Taylor order. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {β' : ℕ → ℕ → ℝ} {m n : ℕ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {X : RawArray p K F}
theorem raw_slow (hc : IsCutoff c)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) (j : ℕ)
    (h : ∀ i ≤ j, scalar c K β' m i) :
    slow (fun n => (K m n : ℝ))
      (fun n => (nativePoly (K m n) (β' m n) c false).coeff j) := by
  let a := fun i n => (nativePoly (K m n) (β' m n) c true).coeff i *
    (((pfDegree (K m n)-i).choose (j-i) : ℕ) : ℂ)
  have t : ∀ i ≤ j, slow (fun n => (K m n : ℝ)) (a i) :=
    fun i hi => slow.mul (h i hi) (choose_slow hk i (j-i))
  refine replace (fixed_sum hk a j t) ?_
  filter_upwards [fits hk j] with n h'
  exact triangle _ _ hc _ h'

theorem bare_slow (hc : IsCutoff c)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) (j : ℕ)
    (h : ∀ i ≤ j, scalar c K β' m i) :
    slow (fun n => (K m n : ℝ)) (fun n =>
      TargetCenteredSusceptibility.read (K m n) (β' m n) c hc ((bareAddMark (K m n))^j)) := by
  refine replace ((slow.const hk (j.factorial : ℂ)).mul (raw_slow hc hk j h)) ?_
  filter_upwards [fits hk j] with n hn
  exact additive_read _ _ hc _ hn

end
end TargetThinSinglets

#print axioms TargetThinSinglets.raw_slow
#print axioms TargetThinSinglets.bare_slow
