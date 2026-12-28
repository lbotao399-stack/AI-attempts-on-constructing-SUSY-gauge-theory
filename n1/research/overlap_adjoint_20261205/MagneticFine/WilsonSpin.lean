import WilsonAlias

/-!
# The Wilson factor and its conjugate at zero and nonzero momentum
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

open Finset UnitAddTorus MeasureTheory Filter Topology
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaCLM)
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAlias947
open XuGap.NativeSmoothBandAliasSum947 (boxProduct)
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.NativeOverlapGradientSymbol947 XuGap.NativeActualSmoothBand947
open XuGap.ActualNativeTorusLift (Torus circleMap)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandHaar (basisSpin haarEntry haarEntry_real)
open XuGap.ActualNativeBandKernel (KOp KOp_basis_entry)
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open XuGap.ActualU1SignScalarU01
variable {p : Fin 4 → ℝ}
abbrev SpinMap := Spin →L[ℂ] Spin

def wilsonPart (p : Fin 4 → ℝ) (b : Bool) : SpinMap :=
  (wilsonW p:ℂ) • 1 + (if b then Complex.I else -Complex.I) • realSlash (fun i => Real.sin (p i))

theorem single_slash (h : ∀ i, |p i| ≤ Real.pi) :
    realSlash (smoothBandWidth 0 p) =
      (((wilsonOmega p + wilsonW p)⁻¹:ℝ):ℂ) • realSlash (fun i => Real.sin (p i)) := by
  rw [realSlash,realSlash,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [single_graph h,div_eq_inv_mul,Complex.ofReal_mul,smul_smul]

theorem single_overlap (h : ∀ i, |p i| ≤ Real.pi) :
    smoothBandOperator 0 p =
      (1/2:ℂ) • (1 + ((wilsonOmega p : ℂ)⁻¹) • wilsonPart p true) := by
  by_cases u : p=0
  · subst p
    have z : realSlash (fun i : Fin 4 => Real.sin ((0:Fin 4 → ℝ) i)) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp [realSlash_apply]
    have w : wilsonW (0:Fin 4 → ℝ) = -1 := by simp [wilsonW,wilsonT,wilsonZ]
    have o : wilsonOmega (0:Fin 4 → ℝ) = 1 := by simp [wilsonOmega,w,wilsonS2]
    rw [smoothBandOperator,if_pos rfl,wilsonPart,o,w,z]
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.smul_apply]
  have a : (wilsonOmega p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (zero_lt_one.trans_le (wilsonOmega_ge_one p)).ne'
  have s : (wilsonOmega p:ℂ) + wilsonW p ≠ 0 := by
    rw [←Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (omega_plus h u).ne'
  rw [smoothBandOperator,if_neg u,graphOverlap,single_energy h u,single_slash h,wilsonPart]
  simp only [ite_true,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_ofNat,Complex.ofReal_inv,smul_add,smul_smul]
  change _ • (1:SpinMap) + _ = _
  rw [←add_assoc,←add_smul]
  congr 2 <;> field_simp
  ring

theorem wilson_times (p : Fin 4 → ℝ) :
    wilsonPart p false * wilsonPart p true = ((wilsonOmega p ^ 2:ℝ):ℂ) • (1:SpinMap) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [wilsonPart,ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,ite_true,
    Bool.false_eq_true,ite_false,map_add,map_smul,realSlash_square,smul_add,smul_smul,
    omega_square,wilsonS2,Complex.ofReal_add,Complex.ofReal_pow]
  rw [←mul_assoc Complex.I (-Complex.I),mul_neg Complex.I,Complex.I_mul_I,neg_neg,one_mul]
  module

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.single_slash
#print axioms XuGap.MagneticGrid.single_overlap
#print axioms XuGap.MagneticGrid.wilson_times
