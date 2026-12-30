import HigherFilter

/-! Continuous polynomial filtering inside the original Haar integral. -/
set_option autoImplicit false
set_option maxRecDepth 7000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open MeasureTheory Gauge1655 Moment1655
open scoped Matrix Polynomial
namespace Higher1655

variable {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Spectral.Order N) (n : ℕ) (even : N.val = 2*n) (ha : 0 < a)
    (Z : ℂ[X]) (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)

def costDensity (h L : ℕ) (U : supportSet β b) : ℝ :=
  powerCost e U.val h L * weightedCoeff β b (spectralWeight β b e h) U

def remainderDensity (h L : ℕ) (U : supportSet β b) : ℝ :=
  gaugeDensity β b U.val * residual e U.val h L

def J (h L : ℕ) : ℝ :=
  ∫ U, remainderDensity β b e h L U ∂supportMeasure β b

theorem remainder_eq (h L : ℕ) :
    remainderDensity β b e h L =
      (weightedCoeff β b (spectralWeight β b e (h+2))) - costDensity β b e h L := by
  funext U
  simp only [remainderDensity, Pi.sub_apply, costDensity, weightedCoeff, spectralWeight, residual]
  ring

include sym even in
theorem remainder_nn (h L : ℕ) (small : h ≤ 1) (U : supportSet β b) :
    0 ≤ remainderDensity β b e h L U :=
  mul_nonneg (gauge_nonneg β b U.val)
    (residual_nonneg e U.val (support_cap β b sym U.val U.property) n even h L small)

include sym even in
theorem J_nn (h L : ℕ) (small : h ≤ 1) : 0 ≤ J β b e h L :=
  integral_nonneg (remainder_nn β b sym e n even h L small)

include even ha vac

theorem cost_int (h L : ℕ) :
    Integrable (costDensity β b e h L) (supportMeasure β b) := by
  haveI : CompactSpace (supportSet β b) :=
    isCompact_iff_compactSpace.mp (isClosed_tsupport _).isCompact
  obtain ⟨D,hD⟩ := (isCompact_range (power_cont β b sym e h L).norm).bddAbove
  exact (spectral_vacuum a β b sym e n even ha Z vac h).1.bdd_mul (c:=D)
    (power_cont β b sym e h L).measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => hD ⟨U,rfl⟩)

theorem remainder_int (h L : ℕ) :
    Integrable (remainderDensity β b e h L) (supportMeasure β b) := by
  rw [remainder_eq]
  exact (spectral_vacuum a β b sym e n even ha Z vac (h+2)).1.sub
    (cost_int a β b sym e n even ha Z vac h L)

theorem J_identity (h L : ℕ) :
    J β b e h L = ‖Z.coeff (h+2)‖ -
      ∫ U, costDensity β b e h L U ∂supportMeasure β b := by
  simp only [J, remainder_eq, Pi.sub_apply]
  rw [integral_sub (spectral_vacuum a β b sym e n even ha Z vac (h+2)).1
    (cost_int a β b sym e n even ha Z vac h L),
    (spectral_vacuum a β b sym e n even ha Z vac (h+2)).2.2]

theorem J_mono (h L : ℕ) (small : h ≤ 1) : J β b e h (L+1) ≤ J β b e h L := by
  apply integral_mono (remainder_int a β b sym e n even ha Z vac h (L+1))
    (remainder_int a β b sym e n even ha Z vac h L)
  intro U
  exact mul_le_mul_of_nonneg_left
    (residual_decreasing e U.val (support_cap β b sym U.val U.property) n even h L small)
    (gauge_nonneg β b U.val)

theorem filtered_bound (h L : ℕ) (small : h ≤ 1) (f : supportSet β b → ℝ)
    (fi : Integrable f (supportMeasure β b)) (fn : ∀ U, 0 ≤ f U)
    (point : ∀ U, f U ^ 2 ≤ weightedCoeff β b (spectralWeight β b e h) U *
      remainderDensity β b e h L U) :
    (∫ U, f U ∂supportMeasure β b) ≤ Real.sqrt (‖Z.coeff h‖ * J β b e h L) := by
  rw [(spectral_vacuum a β b sym e n even ha Z vac h).2.2]
  exact geometric _ f _ _ fi (spectral_vacuum a β b sym e n even ha Z vac h).1
    (remainder_int a β b sym e n even ha Z vac h L) fn
    (weighted_nonneg β b _ (spectral_nonneg β b sym e n even h))
    (remainder_nn β b sym e n even h L small) point


omit ha vac in
theorem low_pair (U : Bkg N) (cap : PlaqBound matter U (1/60))
    (z : Modes N) (hz : resolves e U z) (L : ℕ) (t : ℂ) (ht : t ∈ upper z)
    (soft : (↑(L+1) : ℝ) * q t ≤ 1/2) :
    (Spectral.coeffAt e (zeroPairs U) U).re ≤
      2 * q t * residual e U (zeroPairs U) L := by
  obtain ⟨p,r⟩ := upper_q z (circle e U cap z hz) ht
  have Bern := one_add_mul_le_pow (a := -q t) (by linarith) (L+1)
  rw [← sub_eq_add_neg] at Bern
  have low : 1/2 ≤ (1 - q t)^(L+1) := by linarith
  have mult : 1 ≤ slots z t := by
    unfold slots
    exact_mod_cast (upper_half_pos z (degeneracy e U cap n even z hz).1 ht)
  let F := fun y => slots z y * ((1 - q y)^(L+1) / q y)
  have bound : (1/2) / q t ≤ ∑ y ∈ upper z, F y := by
    calc
      _ = 1 * ((1/2) / q t) := (one_mul _).symm
      _ ≤ F t := mul_le_mul mult (div_le_div_of_nonneg_right low p.le)
        (by positivity) (Nat.cast_nonneg _)
      _ ≤ _ := Finset.single_le_sum (f := F) (fun y hy => by
        obtain ⟨v,w⟩ := upper_q z (circle e U cap z hz) hy
        exact mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (pow_nonneg (sub_nonneg.mpr w.le) _) v.le)) ht
  rw [residual_lead e U cap n even z hz L]
  have bb := (div_le_iff₀ p).mp bound
  change _ ≤ 2 * q t * (_ * ∑ y ∈ upper z, F y)
  nlinarith only [mul_le_mul_of_nonneg_left bb (coeff_leading e U cap n even).le]

end Higher1655
