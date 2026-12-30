import SeaRatio.Fourth

/-! Removing four equal factors proves a comparison with no rank loss or division at a zero. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open Polynomial
variable {ι : Type*} [Fintype ι] (d : ι → ℝ)
theorem level_mono {t x y : ℝ} (hu : t ≤ 1) (hx : 0 ≤ x) (h : x ≤ y) :
    level t x ≤ level t y := by
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2)
    (sub_nonneg.mpr hu))

theorem level_nn {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) (x : ℝ) : 0 ≤ level t x :=
  add_nonneg hl (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _))

variable (hd : ∀ j, d j ∈ Set.Icc (0:ℝ) 1)
  {P : ℂ[X]} {p : ℝ → ℝ} (hp : ∀ m : ℝ, eval (m:ℂ) P = (p m:ℂ))
  (he : P^4 = ∏ j, parcel (d j))

omit [Fintype ι] in
include hd in
theorem partial_ratio (F : Finset ι) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    (∏ j ∈ F, level (d j) x) ≤ ∏ j ∈ F, level (d j) y :=
  Finset.prod_le_prod (fun j _ => level_nn (hd j).1 (hd j).2 _)
    (fun j _ => level_mono (hd j).2 hx h)

include hp he in
theorem fourth_root (m : ℝ) : p m ^ 4 = ∏ j, level (d j) m := by
  have e := congrArg (eval (m:ℂ)) he
  rw [eval_pow,hp,eval_prod] at e
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,e,Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ => parcel_real _ _

include hd hp he

theorem weight_increasing {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y)
    (px : 0 ≤ p x) (py : 0 ≤ p y) : p x ≤ p y := by
  rw [← pow_le_pow_iff_left₀ px py (by decide : (4:ℕ) ≠ 0),
    fourth_root d hp he,fourth_root d hp he]
  exact partial_ratio d hd _ hx h

theorem remove_four {t : ℝ} (ht : 0 < t) (hu : t < 1) (hit : ∃ i, d i = t)
    {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (px : 0 ≤ p x) (py : 0 ≤ p y) :
    p x * level t y ≤ p y * level t x := by
  obtain ⟨F,hc,hf⟩ := four_copies d he ht hu hit
  have hn := level_nn ht.le hu.le
  rw [← pow_le_pow_iff_left₀ (mul_nonneg px (hn y)) (mul_nonneg py (hn x))
    (by decide : (4:ℕ) ≠ 0),mul_pow,mul_pow,fourth_root d hp he,fourth_root d hp he,
    remove_level d hc hf x,remove_level d hc hf y,mul_assoc,mul_assoc,mul_comm (level t y ^ 4)]
  exact mul_le_mul_of_nonneg_right (partial_ratio d hd _ hx h)
    (mul_nonneg (by positivity) (by positivity))

#print axioms XuGap.SeaRatio.level_mono
#print axioms XuGap.SeaRatio.level_nn
#print axioms XuGap.SeaRatio.partial_ratio
#print axioms XuGap.SeaRatio.fourth_root
#print axioms XuGap.SeaRatio.weight_increasing
#print axioms XuGap.SeaRatio.remove_four

end XuGap.SeaRatio
