import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace D06R126Transverse

-- One-slice (= guarded width 1) divided difference.  Geometric two-arc
-- prefactor and factor of q from the divided difference cancel exactly.
theorem dd_kernel (A q X : ℝ) (hq : q ≠ 0)
    (hd : (1-q)^2+q*X ≠ 0) (hp : 1+q ≠ 0) :
    A/q * (1/((1-q)^2+q*X) - 1/(1+q)^2) =
      A*(4-X) / (((1-q)^2+q*X)*(1+q)^2) := by
  field_simp
  ring

noncomputable def kern (A q X : ℝ) := A*(4-X)/(((1-q)^2+q*X)*(1+q)^2)

theorem kern_positive {A q X : ℝ} (ha : 0 ≤ A) (hq : 0 ≤ q)
    (hx : 0 ≤ X) (hp : X ≤ 4) : 0 ≤ kern A q X := by
  unfold kern
  exact div_nonneg (mul_nonneg ha (sub_nonneg.mpr hp))
    (mul_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hq hx)) (sq_nonneg _))

-- A uniform comparison of two native frequencies without q^(-1).
theorem denom_x (g q X Y : ℝ) (hg : 0 ≤ g) (hq : 0 ≤ q)
    (hx : 0 ≤ X) (h4 : X ≤ 4) (hy : Y ≤ 4) :
    X*(g+q*Y) ≤ 4*(g+q*X) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h4) hg,
    mul_nonneg (mul_nonneg hq hx) (sub_nonneg.mpr hy)]

theorem compare_x (a D E X Y : ℝ) (ha : 0 ≤ a)
    (hD : 0 < D) (hE : 0 < E) (hX : 0 ≤ X) (hY : 4-Y ≥ 1)
    (h : X*E ≤ 4*D) :
    X * (a*(4-X)/D) ≤ 16*(a*(4-Y)/E) := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hD hE]
  have h1 : X*E ≥ 0 := mul_nonneg hX hE.le
  calc
    X*(a*(4-X))*E ≤ a*(4*(X*E)) := by
      nlinarith [mul_nonneg (mul_nonneg ha h1) hX]
    _ ≤ a*(4*(4*D)) := by gcongr
    _ ≤ 16*(a*(4-Y))*D := by
      nlinarith [mul_nonneg (mul_nonneg ha hD.le) (show 0 ≤ 4-Y-1 by linarith)]

theorem gap_ratio (g q eta Y : ℝ) (hg : g = 1-q) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (he : 0 ≤ eta) (heg : eta ≤ g) (hy : Y ≤ 4) :
    eta^2*(g^2+q*Y) ≤ 4*g^2 := by
  have h0 : 0 ≤ g := le_trans he heg
  have h1 : g^2+q*Y ≤ 4 := by
    rw [hg]
    nlinarith [mul_nonneg hq (sub_nonneg.mpr hy),
      mul_nonneg (sub_nonneg.mpr hq1) (show 0 ≤ 3+q by linarith)]
  have h2 : eta^2 ≤ g^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr heg) (add_nonneg h0 he)]
  nlinarith [mul_nonneg (sq_nonneg eta) (sub_nonneg.mpr h1)]

theorem abs_soft_error (anchor spectral : ℝ) (hs : 0 ≤ spectral) :
    abs (abs (anchor+spectral) - spectral) ≤ |anchor| := by
  simpa [abs_of_nonneg hs] using abs_abs_sub_abs_le_abs_sub (anchor+spectral) spectral

-- Nonnegative low term gives a two-sided criterion despite contact sign.
theorem soft_equivalence (H L B : ℝ) (h : |H-L| ≤ B) :
    H ≤ L+B ∧ L ≤ H+B := by
  rcases abs_le.mp h with ⟨hle, hge⟩
  constructor <;> linarith

#print axioms dd_kernel
#print axioms kern_positive
#print axioms denom_x
#print axioms compare_x
#print axioms gap_ratio
#print axioms abs_soft_error
#print axioms soft_equivalence
end D06R126Transverse
