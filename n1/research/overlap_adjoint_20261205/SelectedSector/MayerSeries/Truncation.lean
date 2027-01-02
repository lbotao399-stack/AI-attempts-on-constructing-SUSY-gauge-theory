import MayerSeries.Regroup

/-! The absolute integral over every selection of size at least n. Lengths inside the individual ordered paths are still unrestricted. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851
open Matrix MeasureTheory Sprint19 ActualSelectedGramWindowBinding851
open ActiveLaw (active translate exponent squares Integrated)
open WindowLog (mean energy)
open scoped ENNReal
variable {G I R : Type} [Fintype G] [DecidableEq G] [Fintype R]
  (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) {g K : ℝ}
variable (a : Active W Y O g K) (hg : 0 < g)
  {h : (W.active → ℝ) → ℂ}
  (ht : MemLp h (4/3)
    (originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹))

include a ht in
theorem tail (n : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    let A := fullSelectedGram W Y
    let C := actualSymCovariance A O
    let w := mean A O (fullSelectedSource W Y)
    let ν := originalGaussianMeasure944 (active W.active C)⁻¹
    let F := fun t z => factor W Y O g t z * h z
    (∑' t : {t : Finset (RatioLabel G W.active) // n ≤ t.card}, ∫ z, ‖F t.val z‖ ∂ν) ≤
      Real.exp (-energy W Y w / g^2) * (Real.exp
        ((u * Real.exp (2+8*K)) * (Fintype.card W.active * (1/(2*K)/16))) *
          (eLpNorm h (4/3) ν).toReal) / u^n := by
  let ν := originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹
  let x := fun t => ∫ z, ‖factor W Y O g t z * h z‖ ∂ν
  let v : Set (Finset (RatioLabel G W.active)) := {t | n ≤ t.card}
  have nn := fun t => show 0 ≤ x t from integral_nonneg fun _ => norm_nonneg _
  have hu' := zero_lt_one.trans_le hu
  have m := inserted W Y O a ht hu'.le
  have s := (inserted W Y O a ht zero_le_one).2.1
  simp only [one_pow,one_mul] at s
  have b := m.2.1.tsum_subtype_le _ v (fun t => mul_nonneg (pow_nonneg hu'.le _) (nn t))
  dsimp only
  rw [le_div_iff₀ (pow_pos hu' _),mul_comm,← tsum_mul_left]
  refine (Summable.tsum_le_tsum ?_ ((s.subtype (· ∈ v)).mul_left _) (m.2.1.subtype (· ∈ v))).trans
    (b.trans m.2.2)
  exact fun t => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu t.property) (nn _)

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.tail
