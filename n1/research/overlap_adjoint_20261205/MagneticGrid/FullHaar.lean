import XuGap.ActualNativeBandOperatorMoments
import XuGap.NativeSmoothBandGradient947

/-!
# Pointwise Haar inversion at each finite four-momentum for the original operator
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset UnitAddTorus
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.NativeFourier947 XuGap.NativeSmoothBandGradient947
open XuGap.NativeActualSmoothBand947 (smoothBandOperator)
open XuGap.ActualNativeBandHaar (basisSpin haarEntry haarEntry_real)
open XuGap.ActualNativeBandCoefficient (K K_moments_summable)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandKernel (KOp KOp_basis_entry)
open XuGap.ActualNativeBandOperatorMoments
variable {n : ℕ} [NeZero n]

def shiftResidue (n : ℕ) (z : Index) : Fin 4 → ZMod n := fun i => (z i : ZMod n)
def torusMode (k : Fin 4 → ZMod n) :=
  XuGap.ActualNativeTorusLift.circleMap (fun i => centeredMomentum k i/(2*Real.pi))

theorem mode_character (k : Fin 4 → ZMod n) (z : Index) :
    mFourier z (torusMode k) = character k (shiftResidue n z) := by
  change (∏ i, fourier (z i) (torusMode k i)) = ∏ i, ZMod.stdAddChar (k i*(z i : ZMod n))
  apply prod_congr rfl
  intro i _
  have a := ZMod.stdAddChar_coe (N:=n) ((k i).valMinAbs * z i)
  rw [Int.cast_mul,ZMod.coe_valMinAbs] at a
  rw [a,show torusMode k i = ((centeredMomentum k i/(2*Real.pi):ℝ):UnitAddCircle) from rfl,
    fourier_coe_apply]
  change Complex.exp (2*(Real.pi:ℂ)*Complex.I*(z i:ℂ)*
    ((centeredMomentum k i/(2*Real.pi):ℝ):ℂ)/(1:ℂ)) = _
  have hp : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : (n:ℂ)≠0 := by exact_mod_cast NeZero.ne n
  congr 1
  unfold centeredMomentum
  push_cast
  field_simp
  ring

theorem series_entry (k : Fin 4 → ZMod n) (m : ℕ) (i j : Fin 4) :
    HasSum (fun z => character k (shiftResidue n z)*K m i j z)
      (smoothBandOperator m (centeredMomentum k) (basisSpin j) i) := by
  have s : Summable (mFourierCoeff (haarEntry m i j)) :=
    Summable.of_norm (K_moments_summable m i j 0).1
  have a := hasSum_mFourier_series_apply_of_summable s (torusMode k)
  rw [show haarEntry m i j (torusMode k) = _ from
    haarEntry_real m i j _ (centeredMomentum_bound k)] at a
  convert a using 1
  funext z
  rw [mode_character,smul_eq_mul,mul_comm]
  rfl

theorem series_operator (k : Fin 4 → ZMod n) (m : ℕ) :
    HasSum (fun z => character k (shiftResidue n z) • KOp m z)
      (smoothBandOperator m (centeredMomentum k)) := by
  have a : Summable (fun z => character k (shiftResidue n z) • KOp m z) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) (KOp_summable m)
    exact (norm_smul_le (character k (shiftResidue n z)) (KOp m z)).trans_eq
      (by rw [character_norm,one_mul])
  suffices e : (∑' z, character k (shiftResidue n z) • KOp m z) =
      smoothBandOperator m (centeredMomentum k) by
    rw [←e]
    exact a.hasSum
  apply operator_ext
  intro i j
  have b := (entryCLM i j).hasSum a.hasSum
  have c : HasSum (fun z => entryCLM i j (character k (shiftResidue n z) • KOp m z))
      (entryCLM i j (smoothBandOperator m (centeredMomentum k))) := by
    simp only [map_smul,entryCLM_apply,KOp_basis_entry,smul_eq_mul]
    exact series_entry k m i j
  exact b.unique c

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.mode_character
#print axioms XuGap.MagneticGrid.series_entry
#print axioms XuGap.MagneticGrid.series_operator
