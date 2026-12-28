import WilsonSpin

/-!
# The two nearest-neighbor Laurent polynomials on the full momentum torus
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
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusLift (circleRep circleRep_right)
open XuGap.ActualNativeCenteredReduction (centerReal centerIndex centered_abs)
def pointOf (p : Fin 4 → ℝ) : Torus := circleMap (fun i => p i/(2*Real.pi))

theorem cube_covers (x : Torus) :
    ∃ p, (∀ i, |p i| ≤ Real.pi) ∧ pointOf p = x := by
  let y := circleRep x
  let q (i : Fin 4) := y i * (2*Real.pi)
  refine ⟨fun i => centerReal (q i),fun i => centered_abs _,?_⟩
  refine Eq.trans ?_ (circleRep_right x)
  funext i
  change ((centerReal (q i) / (2*Real.pi):ℝ):UnitAddCircle) = (y i:UnitAddCircle)
  rw [QuotientAddGroup.eq,AddSubgroup.mem_zmultiples_iff]
  refine ⟨centerIndex (q i),?_⟩
  rw [zsmul_eq_mul,mul_one,centerReal]
  unfold q
  field_simp [Real.pi_ne_zero]

def stepOf : Option Step → Index
  | none => 0
  | some s => stepVector s

def hopping (b : Bool) : Option Step → SpinMap
  | none => (3:ℂ) • 1
  | some (i,d) => (-1/2:ℂ) • 1 +
    (if b = d then (1/2:ℂ) else -1/2) • gammaCLM i

def fourierWilson (b : Bool) (x : Torus) : SpinMap :=
  ∑ s : Option Step, mFourier (stepOf s) x • hopping b s

theorem radial_character (p : Fin 4 → ℝ) (i : Fin 4) :
    mFourier (stepVector (i,true)) (pointOf p) = (Real.cos (p i):ℂ) + Real.sin (p i)*Complex.I := by
  have a : stepVector (i,true) = (Pi.single i 1:Index) := by
    funext j
    rw [Pi.single_apply]
    simp [stepVector]
  rw [a,mFourier_single]
  change fourier 1 ((p i/(2*Real.pi):ℝ):UnitAddCircle) = _
  rw [fourier_coe_apply,Complex.ofReal_cos,Complex.ofReal_sin,←Complex.exp_mul_I]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

theorem radial_back (p : Fin 4 → ℝ) (i : Fin 4) :
    mFourier (stepVector (i,false)) (pointOf p) = (Real.cos (p i):ℂ) - Real.sin (p i)*Complex.I := by
  have a : stepVector (i,false) = -stepVector (i,true) := by
    funext j
    by_cases e : j=i <;> simp [stepVector,e]
  rw [a,mFourier_neg,radial_character]
  rw [map_add,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,Complex.conj_I,mul_neg,sub_eq_add_neg]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cube_covers
#print axioms XuGap.MagneticGrid.radial_character
#print axioms XuGap.MagneticGrid.radial_back
