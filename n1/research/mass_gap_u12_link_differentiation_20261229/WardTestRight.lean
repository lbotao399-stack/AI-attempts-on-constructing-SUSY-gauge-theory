import XuGap.WardTestJets
import XuGap.WardUndivided

/-!
# The actual derivative of the Dirac contribution to each hit
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {n : ℕ} [NeZero n] {R : LinkRotation n} {g : Config n → Test (Slot n)}
    (U : Config n)

theorem TestPath.dirac_right (hg : TestPath R g) (hu : WilsonOpen U) (i : Slot n) :
    HasDerivAt (fun t => (g (R.flow.move t U) ᵥ* overlap (R.flow.move t U)) i)
      ((rowDot R g U ᵥ* overlap U + g U ᵥ* diracTangent R U) i) 0 := by
  have hd := along_dirac R U hu
  simp only [Pi.add_apply,Matrix.vecMul,dotProduct,← Finset.sum_add_distrib]
  apply HasDerivAt.sum
  intro j _
  have he := (hg U hu j).at_zero.mul (hd.entry j i).at_zero
  rw [R.flow.zero] at he
  exact he

theorem TestPath.dirac_dot (hg : TestPath R g) (hu : WilsonOpen U) :
    rowDot R (fun V => g V ᵥ* overlap V) U =
      rowDot R g U ᵥ* overlap U + g U ᵥ* diracTangent R U := by
  funext i
  exact (hg.dirac_right U hu i).deriv

theorem charge_product {u v : Config n → Test (Slot n)} (hu : TestPath R u)
    (hv : TestPath R v) (h : WilsonOpen U) :
    velocity R.flow (fun V => chargePair charge (u V) (v V)) U =
      chargePair charge (rowDot R u U) (v U) + chargePair charge (u U) (rowDot R v U) := by
  have hd := Frame.varying_pair (C := charge)
    (u := fun t => u (R.flow.move t U)) (v := fun t => v (R.flow.move t U))
    (p := rowDot R u U) (q := rowDot R v U)
    (fun i => (hu U h i).at_zero) (fun i => (hv U h i).at_zero)
  simp only [R.flow.zero] at hd
  exact hd.deriv

#print axioms XuGap.Measured.TestPath.dirac_right
#print axioms XuGap.Measured.TestPath.dirac_dot
#print axioms XuGap.Measured.charge_product

end XuGap.Measured
