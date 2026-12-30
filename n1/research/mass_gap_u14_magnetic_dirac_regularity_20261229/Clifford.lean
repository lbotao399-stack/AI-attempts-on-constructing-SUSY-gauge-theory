import Regularity.SmoothFiber
import LinkChange
import WordMoment
import XuGap.ActualU1WilsonFrameU01

/-!
# Clifford multiplication commutes with the winding on the actual fibers
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)


open XuGap.ActualU1WilsonFrameU01 (gamma_sq gamma_cliff gamma_star)

def spinSide (i : Fin 4) : Spin →ₗ[ℂ] Spin :=
  asSite.symm.toLinearMap.comp ((gammaSpin i).mulVecLin.comp asSite.toLinearMap)

def G (i : Fin 4) : Fiber →ₗ[ℂ] Fiber where
  toFun v := asSite.symm fun j => spinSide i (v j)
  map_add' v w := by
    apply PiLp.ext
    intro j
    exact map_add (spinSide i) (v j) (w j)
  map_smul' r v := by
    apply PiLp.ext
    intro j
    exact map_smul (spinSide i) r (v j)

theorem gamma_eval (i : Fin 4) (v : Fiber) (j : Fin 3) :
    (G i v) j = spinSide i (v j) := rfl

theorem spin_eval (i : Fin 4) (v : Spin) :
    asSite (spinSide i v) = gammaSpin i *ᵥ asSite v := rfl

theorem involution (i : Fin 4) (v : Fiber) : G i (G i v) = v := by
  apply PiLp.ext
  intro k
  apply asSite.injective
  rw [gamma_eval,gamma_eval,spin_eval,spin_eval,mulVec_mulVec,gamma_sq,one_mulVec]

theorem anticommutation (i j : Fin 4) (h : i ≠ j) (v : Fiber) :
    G i (G j v) = -G j (G i v) := by
  apply PiLp.ext
  intro k
  change (G i (G j v)) k = -((G j (G i v)) k)
  apply asSite.injective
  simp only [gamma_eval,map_neg,spin_eval,mulVec_mulVec]
  rw [gamma_cliff i j h,neg_mulVec]

theorem spin_inner (v w : Spin) :
    ⟪v,w⟫_ℂ = star (asSite v) ⬝ᵥ asSite w := by
  rw [PiLp.inner_apply]
  simp only [dotProduct,Pi.star_apply,RCLike.inner_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem symmetric (i : Fin 4) (u v : Fiber) :
    ⟪G i u,v⟫_ℂ = ⟪u,G i v⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gamma_eval,gamma_eval,spin_inner,spin_inner,spin_eval,spin_eval,star_mulVec,
    dotProduct_mulVec,show (gammaSpin i)ᴴ = gammaSpin i from gamma_star i]

theorem commutes (i : Fin 4) (g : SU2) (u : Fiber) :
    G i (fiberAct g u) = fiberAct g (G i u) := by
  rw [←physical_rotation,←physical_rotation]
  apply PiLp.ext
  intro j
  have a (v : Fiber) : rotate (fundamental g) v j =
      ∑ l, (realCoeff j (fundamental g * colorBasis l * star (fundamental g)):ℂ) • v l := rfl
  simp only [gamma_eval,a,map_sum,map_smul]

theorem Test.cliff {v : Vec → Fiber} (p : Test v) (i : Fin 4) :
    Test (fun x => G i (v x)) := by
  refine ⟨((G i).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp p.smooth,?_⟩
  intro x j
  simp only [p.seam x j,commutes]

#print axioms XuGap.MagneticGrid.Regularity.spinSide
#print axioms XuGap.MagneticGrid.Regularity.G
#print axioms XuGap.MagneticGrid.Regularity.gamma_eval
#print axioms XuGap.MagneticGrid.Regularity.spin_eval
#print axioms XuGap.MagneticGrid.Regularity.involution
#print axioms XuGap.MagneticGrid.Regularity.anticommutation
#print axioms XuGap.MagneticGrid.Regularity.spin_inner
#print axioms XuGap.MagneticGrid.Regularity.symmetric
#print axioms XuGap.MagneticGrid.Regularity.commutes
#print axioms XuGap.MagneticGrid.Regularity.Test.cliff

end XuGap.MagneticGrid.Regularity
