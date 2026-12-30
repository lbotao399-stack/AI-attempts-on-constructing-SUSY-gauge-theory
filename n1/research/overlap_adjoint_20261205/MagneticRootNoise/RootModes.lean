import RootResponse

/-!
# Summation by parts for the local Laplacian on the original rooted mesh
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
open XuGap.NativeFourier947 (character character_norm character_sum character_symm)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.NativeFourierParseval947 (transform transform_parseval_inner)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_positive)
open XuGap.ActualMagneticSignedPaths (Step)

def rootStencil {F : Type*} [CommRing F] (f : Site n → F) (x : Site n) :=
  ∑ i : Fin 4, (f x - f (advance x i) + (f x - f (retreat x i)))

variable {F : Type*} [CommRing F]

theorem rootStencil.axis (f g : Site n → F) (i : Fin 4) :
    ∑ z, g z * (f z - f (advance z i) + (f z - f (retreat z i))) =
    ∑ z, (g z - g (advance z i)) * (f z - f (advance z i)) := by
  simp only [mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have b : ∑ z, g z * (f z - f (retreat z i)) =
      -∑ z, g (advance z i) * (f z - f (advance z i)) := by
    rw [← Equiv.sum_comp (stepPerm (i,true)) (fun z => g z * (f z - f (retreat z i))),
      ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    change g (advance z i) * (f (advance z i) - f (retreat (advance z i) i)) = _
    rw [forward_back,← mul_neg,neg_sub]
  rw [b,sub_eq_add_neg]

theorem rootStencil.edges (f g : Site n → F) :
    ∑ z, g z * rootStencil f z =
    ∑ p : Link n, (g p.1 - g (headSite p)) * (f p.1 - f (headSite p)) := by
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [rootStencil,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Eq.trans (sum_congr rfl fun i _ => rootStencil.axis f g i) ?_
  exact Finset.sum_comm

theorem rootStencil.symmetry (f g : Site n → F) :
    ∑ z, g z * rootStencil f z = ∑ z, f z * rootStencil g z := by
  rw [rootStencil.edges,rootStencil.edges]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem rootStencil.point (x : Site n) (f : Site n → ℝ) :
    rootStencil f x = rootEnergy (rootPoint x) f := by
  let d : Site n → ℝ := fun z => if z=x then 1 else 0
  have e : ∑ z, d z * rootStencil f z = rootStencil f x := by simp [d,ite_mul]
  rw [←e,rootStencil.edges]
  simp only [rootEnergy,rootEdge,rootPoint,sub_sub_sub_cancel_right,d]

theorem rootGreen.stencil (h : rootGreen x f) : rootStencil f = rootPoint x := by
  funext z
  have e := congrFun h.lap z
  change rootEnergy (rootPoint z) f + ∑ y, f y = _ at e
  rwa [h.1,add_zero,←rootStencil.point] at e

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootStencil.axis
#print axioms XuGap.MagneticGrid.Centered.rootStencil.edges
#print axioms XuGap.MagneticGrid.Centered.rootStencil.symmetry
#print axioms XuGap.MagneticGrid.Centered.rootStencil.point
#print axioms XuGap.MagneticGrid.Centered.rootGreen.stencil

/-!
# Character eigenvectors on all sites including wraps and the zero frequency
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
open XuGap.NativeFourier947 (character character_norm character_sum character_symm)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.NativeFourierParseval947 (transform transform_parseval_inner)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_positive)
open XuGap.ActualMagneticSignedPaths (Step)

def rootChart (n : ℕ) [NeZero n] : Site n ≃ FlatSite n :=
  (nativeIndex n).trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv n).toEquiv)

theorem rootChart.forward (x : Site n) (i : Fin 4) :
    rootChart n (advance x i) = rootChart n x + coordinateStep i := by
  funext j
  change ZMod.finEquiv n (coord (advance x i) j) =
    ZMod.finEquiv n (coord x j) + (if j=i then 1 else 0)
  by_cases e : i=j
  · simp [coord_next,e]
  simp [coord_next,e,Ne.symm e]

theorem rootChart.backward (x : Site n) (i : Fin 4) :
    rootChart n (retreat x i) = rootChart n x - coordinateStep i := by
  apply eq_sub_iff_add_eq.mpr
  rw [←rootChart.forward,back_forward]

def rootWave (l : FlatSite n) (x : Site n) : ℂ := star (character (rootChart n x) l)

theorem rootWave.mode (l : FlatSite n) (x : Site n) :
    rootStencil (rootWave l) x = rootWave l x * (freqEnergy l:ℂ) := by
  simp only [rootStencil,rootWave,rootChart.forward,rootChart.backward]
  exact (centered_phase (rootChart n x) l).symm

theorem rootWave.unit (l : FlatSite n) (x : Site n) : ‖rootWave l x‖ = 1 := by
  simp only [rootWave,norm_star,character_norm]

theorem rootWave.cancel (l : FlatSite n) (hl : l ≠ 0) : ∑ x, rootWave l x = 0 := by
  simp only [rootWave,character_symm _ l,←star_sum]
  rw [Equiv.sum_comp (rootChart n) (character l),character_sum,if_neg hl,star_zero]

def rootMode (f : Site n → ℝ) (l : FlatSite n) : ℂ :=
  ∑ z, rootWave l z * (f z:ℂ)

theorem rootMode.eq (f : Site n → ℝ) (l : FlatSite n) :
    rootMode f l = transform (fun z => (f ((rootChart n).symm z):ℂ)) l := by
  rw [rootMode,transform,← Equiv.sum_comp (rootChart n)]
  simp only [rootWave,character_symm _ l,Equiv.symm_apply_apply,smul_eq_mul]

theorem rootMode.stencil (f : Site n → ℝ) (l : FlatSite n) :
    rootMode (rootStencil f) l = (freqEnergy l:ℂ) * rootMode f l := by
  have a (x : Site n) : ((rootStencil f x:ℝ):ℂ) = rootStencil (fun z => (f z:ℂ)) x := by
    simp only [rootStencil,Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_sub]
  simp only [rootMode,a]
  rw [rootStencil.symmetry,Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [rootWave.mode]
  ring

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootChart.forward
#print axioms XuGap.MagneticGrid.Centered.rootChart.backward
#print axioms XuGap.MagneticGrid.Centered.rootWave.mode
#print axioms XuGap.MagneticGrid.Centered.rootWave.unit
#print axioms XuGap.MagneticGrid.Centered.rootWave.cancel
#print axioms XuGap.MagneticGrid.Centered.rootMode.eq
#print axioms XuGap.MagneticGrid.Centered.rootMode.stencil

/-!
# Scalar bond energy at every finite period, with the constant mode kept explicit
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {u v : Fields n}

open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Link advance colorBasis)
open XuGap.ActualU1AdjointAlgebraU01 (colorCoeff colorCoeff_formula)
open Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (coord)
variable [NeZero n] {f g : Site n → ℝ} {x : Site n}
open XuGap.NativeFourier947 (character character_norm character_sum character_symm)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.NativeFourierParseval947 (transform transform_parseval_inner)
open XuGap.ActualNativeSobolev (freqEnergy freqEnergy_nonneg)
open XuGap.ActualNativeInverseSum (freq_positive)
open XuGap.ActualMagneticSignedPaths (Step)

def rootImpulse (x z : Site n) : ℝ := if z = x then 1 else 0

theorem rootMode.impulse (x : Site n) (l : FlatSite n) :
    rootMode (rootImpulse x) l = rootWave l x := by
  simp [rootMode,rootImpulse,apply_ite Complex.ofReal,mul_ite]

theorem rootMode.point (x : Site n) (l : FlatSite n) (hl : l ≠ 0) :
    rootMode (rootPoint x) l = rootWave l x := by
  unfold rootMode rootPoint
  simp only [Complex.ofReal_sub,mul_sub,sum_sub_distrib,←Finset.sum_mul,
    rootWave.cancel l hl,zero_mul,sub_zero]
  exact rootMode.impulse x l

theorem rootGreen.mode (a : rootGreen x f) (l : FlatSite n) (hl : l ≠ 0) :
    (freqEnergy l:ℂ) * rootMode f l = rootWave l x := by
  rw [←rootMode.stencil,a.stencil,rootMode.point x l hl]

theorem rootMode.inner (f g : Site n → ℝ) :
    ∑ l, ⟪rootMode f l,rootMode g l⟫_ℂ = (n:ℂ)^4 * ∑ z, ((f z * g z:ℝ):ℂ) := by
  simp_rw [rootMode.eq]
  rw [transform_parseval_inner,← Equiv.sum_comp (rootChart n)]
  simp [RCLike.inner_apply,mul_comm]

theorem rootEnergy.fourier (f : Site n → ℝ) :
    (n:ℝ)^4 * rootEnergy f f = ∑ l, freqEnergy l * ‖rootMode f l‖^2 := by
  have a := rootMode.inner f (rootStencil f)
  rw [←Complex.ofReal_sum,rootStencil.edges] at a
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_sum]
  refine a.symm.trans (sum_congr rfl fun l _ => ?_)
  rw [rootMode.stencil,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem rootMode.minus (f g : Site n → ℝ) (l : FlatSite n) :
    rootMode (f-g) l = rootMode f l - rootMode g l := by
  simp only [rootMode,Pi.sub_apply,Complex.ofReal_sub,mul_sub,sum_sub_distrib]

theorem rootMode.plus (f g : Site n → ℝ) (t : ℝ) (l : FlatSite n) :
    rootMode (f + t • g) l = rootMode f l + (t:ℂ) * rootMode g l := by
  simp only [rootMode,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,
    mul_add,sum_add_distrib,Finset.mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.rootMode.impulse
#print axioms XuGap.MagneticGrid.Centered.rootMode.point
#print axioms XuGap.MagneticGrid.Centered.rootGreen.mode
#print axioms XuGap.MagneticGrid.Centered.rootMode.inner
#print axioms XuGap.MagneticGrid.Centered.rootEnergy.fourier
#print axioms XuGap.MagneticGrid.Centered.rootMode.minus
#print axioms XuGap.MagneticGrid.Centered.rootMode.plus
