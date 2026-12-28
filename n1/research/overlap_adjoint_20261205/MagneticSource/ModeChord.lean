import ModeInvert
import CharacterBound

/-!
# Two frequency differences of the actual Fourier phase
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator smoothBandGradient_uniform)
open XuGap.ActualNativeInverseSum XuGap.ActualNativeSobolev
variable {n : ℕ} [NeZero n]
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp KOp_weighted_summable KOp_weighted_uniform)
open scoped ComplexConjugate

theorem char_first (k v : FlatSite n) (i : Fin 4) :
    character (k+coordinateStep i) v = character k v * ZMod.stdAddChar (v i) := by
  rw [character_symm,←character_mul,character_coordinate,character_symm]

theorem char_back (k v : FlatSite n) (i : Fin 4) :
    character (k-coordinateStep i) v = character k v * star (ZMod.stdAddChar (v i)) := by
  rw [sub_eq_add_neg,character_symm,←character_mul,←character_star,
    character_coordinate,character_symm]

theorem circle_energy (z : ℂ) (h : ‖z‖ = 1) :
    (1-z)+(1-star z) = (‖z-1‖:ℂ)^2 := by
  have u : z*star z = 1 := by rw [Complex.star_def,Complex.mul_conj',h]; norm_num
  rw [←Complex.mul_conj',←Complex.star_def,star_sub,star_one]
  linear_combination -u

theorem center_chord (k v : FlatSite n) (i : Fin 4) :
    (character k v - character (k+coordinateStep i) v) +
    (character k v - character (k-coordinateStep i) v) =
      character k v * (‖ZMod.stdAddChar (v i)-1‖:ℂ)^2 := by
  rw [char_first,char_back,←circle_energy _ (stdChar_norm _)]
  ring

theorem index_chord (n : ℕ) [NeZero n] (z : Index) (i : Fin 4) :
    ‖ZMod.stdAddChar (shiftResidue n z i)-1‖ ≤
      8*(n:ℝ)⁻¹*(1+indexLength z) := by
  have a : |(z i:ℝ)| ≤ indexLength z :=
    single_le_sum (f := fun j => |(z j:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)
  rw [show shiftResidue n z i = ((z i):ZMod n) from rfl,ZMod.stdAddChar_coe,
    show 2*(Real.pi:ℂ)*Complex.I*(z i:ℂ)/(n:ℂ) =
      ((2*Real.pi*(z i:ℝ)*(n:ℝ)⁻¹:ℝ):ℂ)*Complex.I by push_cast; ring]
  refine (exponential_chord _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹),mul_right_comm 8]
  have h : 2*Real.pi ≤ 8 := by linarith only [Real.pi_lt_four]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h (a.trans (le_add_of_nonneg_left zero_le_one))
    (abs_nonneg _) (by norm_num)) (by positivity)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.char_first
#print axioms XuGap.MagneticGrid.char_back
#print axioms XuGap.MagneticGrid.circle_energy
#print axioms XuGap.MagneticGrid.center_chord
#print axioms XuGap.MagneticGrid.index_chord
