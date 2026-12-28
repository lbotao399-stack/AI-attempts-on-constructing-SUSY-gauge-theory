import FineStage

/-!
# The exact width-one symbol in the centered Brillouin cube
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
theorem alias_singleton : centeredAliases 0 = {0} := by
  ext z
  simp only [centeredAliases,Fintype.mem_piFinset,mem_Icc,Nat.cast_zero,neg_zero,
    mem_singleton]
  exact ⟨fun h => funext fun i => le_antisymm (h i).2 (h i).1,
    fun h i => by rw [h]; exact ⟨le_rfl,le_rfl⟩⟩

theorem box_single {t : ℝ} (h : |t| ≤ Real.pi) : boxFactor 1 t = 1 := by
  by_cases q : t = 0
  · simp [boxFactor,q]
  have s := half_sin_lower t h
  have r : 0 < |Real.sin (t/2)| := (div_pos (abs_pos.mpr q) Real.pi_pos).trans_le s
  simp [boxFactor,q,(abs_pos.mp r)]

theorem single_graph (h : ∀ i, |p i| ≤ Real.pi) (i : Fin 4) :
    smoothBandWidth 0 p i = Real.sin (p i) / (wilsonOmega p + wilsonW p) := by
  have b : boxProduct 1 p = 1 := prod_eq_one fun j _ => box_single (h j)
  have a : aliasArg 1 p 0 = p := by ext; simp [aliasArg]
  simp only [smoothBandWidth,smoothGraphVector,alias_singleton,sum_singleton,graphTerm,
    Nat.mul_zero,Nat.zero_add,a,b,Nat.cast_one,inv_one,one_pow,one_mul]

theorem omega_square (p : Fin 4 → ℝ) :
    wilsonOmega p ^ 2 = wilsonW p ^ 2 + wilsonS2 p :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _)))

theorem omega_plus (h : ∀ i, |p i| ≤ Real.pi) (u : p ≠ 0) :
    0 < wilsonOmega p + wilsonW p := by
  have e := wilsonT_norm_lower p h
  have f : 0 < 2*(‖p‖/Real.pi)^2 := by have := norm_pos_iff.mpr u; positivity
  refine (f.trans_le e).trans_le ?_
  unfold wilsonW
  linarith only [wilsonOmega_ge_one p]

theorem single_energy (h : ∀ i, |p i| ≤ Real.pi) (u : p ≠ 0) :
    graphEnergy (smoothBandWidth 0 p) = (wilsonOmega p + wilsonW p)/(2*wilsonOmega p) := by
  have op := omega_plus h u
  have o : 0 < wilsonOmega p := zero_lt_one.trans_le (wilsonOmega_ge_one p)
  have b : realGraphSize (smoothBandWidth 0 p) =
      wilsonS2 p/(wilsonOmega p + wilsonW p)^2 := by
    simp only [realGraphSize,single_graph h,div_pow,←sum_div,wilsonS2]
  rw [graphEnergy,b,inv_eq_iff_eq_inv]
  field_simp
  linear_combination -(wilsonOmega p + wilsonW p) * omega_square p

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.alias_singleton
#print axioms XuGap.MagneticGrid.box_single
#print axioms XuGap.MagneticGrid.single_graph
#print axioms XuGap.MagneticGrid.omega_square
#print axioms XuGap.MagneticGrid.omega_plus
#print axioms XuGap.MagneticGrid.single_energy
