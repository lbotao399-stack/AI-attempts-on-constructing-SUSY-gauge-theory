import ExactContacts.NativeGauge
import WideHaar

/-!
# Entrywise link perturbations inside an operator norm patch

Use one finite dimensional operator on two by two matrices. Its
norm is independent of the link, the field and the lattice side.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open scoped Matrix.L2OpNorm

def linkMatrix : (Fin 2 → Fin 2 → ℂ) →L[ℂ] Mat2 :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).toLinearMap

theorem link_bound (u v : SU2) {r : ℝ} (p : 0 ≤ r)
    (h : ∀ i j, ‖fundamental u i j - fundamental v i j‖ ≤ r) :
    ‖fundamental u - fundamental v‖ ≤ ‖linkMatrix‖ * r := by
  let f := fun i j => fundamental u i j - fundamental v i j
  have a : ‖f‖ ≤ r := (pi_norm_le_iff_of_nonneg p).mpr fun i =>
    (pi_norm_le_iff_of_nonneg p).mpr (h i)
  exact (linkMatrix.le_opNorm f).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _))

theorem entry_patch {ρ : ℝ} (q : 0 < ρ) {U V : Config n}
    (h : ∀ l i j, ‖fundamental (U l) i j - fundamental (V l) i j‖ ≤
      ρ/(‖linkMatrix‖+1)/n) :
    U ∈ patch V (ρ/n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  refine (patch_mem _ _ _).mpr fun l => (link_bound _ _ (by positivity) (h l)).trans_lt ?_
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hn,← mul_div_assoc,
    div_lt_iff₀ (by positivity)]
  linarith only [q]

theorem entry_small {η : ℝ} (h : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)^4)⁻¹ ≤ η/n := by
  have g : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)^3) atTop (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.pow 3)
  filter_upwards [g.eventually_lt_const h] with n hn
  rw [inv_pow] at hn
  rw [div_eq_mul_inv,show (n:ℝ)^4 = n^3*n by ring,mul_inv]
  exact mul_le_mul_of_nonneg_right hn.le (by positivity)

end ExactContacts.Marked
