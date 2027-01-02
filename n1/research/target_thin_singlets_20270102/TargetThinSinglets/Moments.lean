import TargetThinSinglets.Translation
import TargetThinSinglets.Upper
import TargetThinSinglets.Additive

/-! Upper estimates on the shifted moments suffice for the unshifted moments. The converse uses signed binomial sums with controlled coefficients. -/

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
def moments (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c) (j : ℕ) : ℂ :=
  TargetCenteredSusceptibility.read N β c hc (neutral N ^ j)

theorem restored (N : ℕ+) (β : ℝ) (hc : IsCutoff c) (j : ℕ) :
    TargetCenteredSusceptibility.read N β c hc (bareAddMark N ^ j) =
      ∑ i ∈ range (j+1), ((((j.choose i : ℝ) * (pfDegree N : ℝ)^(j-i)) : ℝ) : ℂ) *
        moments N β c hc i := by
  have e := translate_read hc β (neutral N) (pfDegree N) j
  rw [offset,sub_add_cancel] at e
  simpa only [moments,offset,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow] using e

theorem moment_slow (hc : IsCutoff c)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) (j : ℕ)
    (h : ∀ i ≤ j, scalar c K β' m i) :
    slow (fun n => (K m n : ℝ)) (fun n => moments (K m n) (β' m n) c hc j) := by
  let a := fun i n => ((j.choose i : ℂ) * (-(pfDegree (K m n) : ℂ))^(j-i)) *
    TargetCenteredSusceptibility.read (K m n) (β' m n) c hc (bareAddMark (K m n) ^ i)
  have d : slow (fun n => (K m n : ℝ)) (fun n => -(pfDegree (K m n) : ℂ)) := by
    intro ε he
    filter_upwards [degree_slow hk ε he] with n hn
    simpa using hn
  have t : ∀ i ≤ j, slow (fun n => (K m n : ℝ)) (a i) :=
    fun i hi => ((slow.const hk (j.choose i : ℂ)).mul (power hk d (j-i))).mul
      (bare_slow hc hk i fun k hki => h k (hki.trans hi))
  refine replace (fixed_sum hk a j t) (Eventually.of_forall fun n => ?_)
  rw [moments,offset,sub_eq_add_neg,← neg_smul]
  exact translate_read hc _ _ _ _

theorem bare_upper (hc : IsCutoff c)
    (hk : Tendsto (fun n => (K m n : ℝ)) atTop atTop) (j : ℕ)
    (h : ∀ i ≤ j, upper (fun n => (K m n : ℝ)) (fun n => moments (K m n) (β' m n) c hc i)) :
    upper (fun n => (K m n : ℝ)) (fun n =>
      TargetCenteredSusceptibility.read (K m n) (β' m n) c hc (bareAddMark (K m n) ^ j)) := by
  simp_rw [restored]
  exact upper.sum hk (fun i n => _ * moments (K m n) (β' m n) c hc i) j
    fun i hi => (h i hi).mul
      ((slow.const hk (j.choose i : ℝ)).mul ((degree_slow hk).pow hk (j-i))) (fun n => by positivity)

end
end TargetThinSinglets

#print axioms TargetThinSinglets.moments
#print axioms TargetThinSinglets.restored
#print axioms TargetThinSinglets.moment_slow
#print axioms TargetThinSinglets.bare_upper
