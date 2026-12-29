import XuGap.Sprint09Native
import Mathlib.Data.Complex.Trigonometric

/-!
Literal first Fourier phases on the original periodic sites. V is a unitary
change of coordinates from the quartet-ordered R modes to the site basis.
The bound is pointwise for every V, so no selection of an eigenbasis is used
in the one-spectrum majorant.
-/
namespace XuGap.Sprint09
noncomputable section
open Finset MeasureTheory ActualFiniteSU2OverlapU01
open scoped ENNReal Classical Matrix

variable {n : ℕ} [NeZero n]

abbrev Frame (n : ℕ) := Matrix.unitaryGroup (Modes (Quartet n)) ℂ

def positions (n : ℕ) : Modes (Quartet n) ≃ Slot n :=
  Fintype.equivOfCardEq (by
    simp only [Modes, Quartet, Slot, Site, Fintype.card_prod, Fintype.card_fin]
    ring)

def angle (ν : Fin 4) (i : Modes (Quartet n)) : ℝ :=
  2 * Real.pi * ((coord (positions n i).1 ν).val : ℝ) / (n : ℝ)

def sitePhase (n : ℕ) [NeZero n] (ν : Fin 4) : Frame n :=
  ⟨Matrix.diagonal (fun i => Complex.exp ((angle ν i : ℂ) * Complex.I)), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]⟩

def phased (V : Frame n) (ν : Fin 4) : Frame n := V⁻¹ * sitePhase n ν * V

def signedValue (U : Config n) (q : ℝ) (i : Modes (Quartet n)) : ℝ :=
  let x := fineSpectrum U
  let v := q * x.s i.1 / x.c i.1
  if i.2.val < 2 then v else -v

theorem signed_radius (U : Config n) (hu : IsUnit (overlap U)) {q : ℝ} (hq : 0 < q)
    (i : Modes (Quartet n)) :
    |signedValue U q i| * (fineSpectrum U).c i.1 = q * (fineSpectrum U).s i.1 := by
  have hc := fine_height_positive U hu i.1
  have hs := (fineSpectrum U).hs i.1
  have hv := div_nonneg (mul_nonneg hq.le hs) hc.le
  unfold signedValue
  dsimp only
  split <;> simp only [abs_neg, abs_of_nonneg hv, div_mul_cancel₀ _ hc.ne']

def nativeNear (a δ κ β q : ℝ) (G : Finset ℝ) (U : Config n) (V : Frame n) : ℝ :=
  if IsUnit (overlap U) then nearRead (fineSpectrum U) (signedValue U q)
    (phased V) a δ κ (rootDensity β U) G else 0

theorem nativeNear_bound (a δ β : ℝ) {κ q : ℝ} (hk : 0 ≤ κ) (hk' : κ < 1)
    (hq : 0 < q) (G : Finset ℝ) (U : Config n) (V : Frame n) :
    nativeNear a δ κ β q G U V ≤ 32 * originalStrip a δ κ β q G U := by
  unfold nativeNear
  split
  next hu =>
    unfold originalStrip
    rw [mul_comm q (rootDensity β U)]
    exact near_occupancy _ _ _ hk hk' hq (fine_height_positive U hu)
      (signed_radius U hu hq) _ _ _ _
  next hu =>
    rw [original_singular_strip _ _ _ _ _ _ _ hu, mul_zero]

theorem nativeNear_haar (m : ℕ) (p : ℕ → Config n) (a δ β : ℝ)
    {κ q : ℝ} (hk : 0 ≤ κ) (hk' : κ < 1) (hq : 0 < q)
    (G : Finset ℝ) (V : Config n → Frame n) :
    ((m+1 : ℕ) : ℝ≥0∞) *
      (∫⁻ U, ENNReal.ofReal (nativeNear a δ κ β q G U (V U)) ∂linkMeasure n) ≤
    32 * ∫⁻ U, ENNReal.ofReal (originalVisits m p a δ κ β q G U) ∂linkMeasure n := by
  have hh := original_occupancy m p a δ κ β q G
  refine le_trans ?_ (mul_le_mul_left' hh 32)
  rw [mul_left_comm 32]
  refine mul_le_mul_left' ?_ _
  rw [← lintegral_const_mul' (32:ℝ≥0∞) _ (by norm_num)]
  apply lintegral_mono
  intro U
  have he := ENNReal.ofReal_le_ofReal (nativeNear_bound a δ β hk hk' hq G U (V U))
  rw [ENNReal.ofReal_mul (by norm_num)] at he
  simpa using he

end
end XuGap.Sprint09

#print axioms XuGap.Sprint09.signed_radius
#print axioms XuGap.Sprint09.nativeNear_bound
#print axioms XuGap.Sprint09.nativeNear_haar
