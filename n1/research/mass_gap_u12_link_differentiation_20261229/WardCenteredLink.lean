import XuGap.WardEquations
import XuGap.WardChange

/-!
# The density term and the centered spin action on the same sea
-/

noncomputable section
open Filter
open scoped Topology Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {n : ℕ} [NeZero n] (R : LinkRotation n) (β m : ℝ)

def centeredSea (m : ℝ) (U : Config n) : Ket (Slot n) :=
  (fieldKet U m).comp (twisted (auxiliary n))

def centeredValue (U : Config n) : Ket (Slot n) :=
  gaugeFactor β U • centeredSea m U

def centeredSpin (U : Config n) : Acting (Slot n) :=
  spinMatrix (physicalFrame n) charge (massTangent R m U)

def centeredResponse (U : Config n) : Ket (Slot n) :=
  velocity R.flow (gaugeFactor β) U • centeredSea m U +
    (centeredValue β m U).comp (centeredSpin R m U)

variable (U : Config n) (a : Bra (Slot n))

theorem centered_amplitude :
    centeredValue β m U a = amplitude β m (twisted (auxiliary n) a) U := rfl

theorem centered_grad :
    centeredResponse R β m U a = response R β m (twisted (auxiliary n) a) U := by
  simp only [centeredResponse,centeredValue,centeredSpin,centeredSea,response,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
  rw [← rotate_gaussian (majoranaMatrix U m) charge (massTangent R m U) a]
  rfl

theorem centered_along : Along R.flow (fun V => centeredValue β m V a) U :=
  along_amplitude R β m (twisted (auxiliary n) a) U

theorem centered_fixed :
    HasDerivAt (fun t => centeredValue β m (R.flow.move t U) a)
      (centeredResponse R β m U a) 0 := by
  rw [centered_grad]
  exact amplitude_derivative R β m (twisted (auxiliary n) a) U

theorem centered_dead (hz : gaugeDensity β U = 0) :
    centeredValue β m U = 0 ∧ centeredResponse R β m U = 0 := by
  have he : centeredValue β m U = 0 := by
    simp only [centeredValue,gaugeFactor,hz,Complex.ofReal_zero,zero_smul]
  refine ⟨he,?_⟩
  simp only [centeredResponse,factor_zero R β U hz,he,zero_smul,LinearMap.zero_comp,zero_add]

theorem centered_skew (ha : gaugeDensity β U ≠ 0) :
    (charge * massTangent R m U : Op n)ᵀ = -(charge * massTangent R m U : Op n) := by
  ext i j
  change (charge * massTangent R m U : Op n) j i =
    -(charge * massTangent R m U : Op n) i j
  apply (majorana_live R β m U ha j i).unique
  apply (majorana_live R β m U ha i j).neg.congr_of_eventuallyEq
  filter_upwards [density_live R β U ha] with t ht
  have h := skew_majorana β (R.flow.move t U) m ht
  let e := slotOrder n
  simpa only [orderedMatrix,e,Equiv.symm_apply_apply,Pi.neg_apply] using h (e i) (e j)

#print axioms XuGap.Measured.centeredSea
#print axioms XuGap.Measured.centeredValue
#print axioms XuGap.Measured.centeredSpin
#print axioms XuGap.Measured.centeredResponse
#print axioms XuGap.Measured.centered_amplitude
#print axioms XuGap.Measured.centered_grad
#print axioms XuGap.Measured.centered_along
#print axioms XuGap.Measured.centered_fixed
#print axioms XuGap.Measured.centered_dead
#print axioms XuGap.Measured.centered_skew

end XuGap.Measured
