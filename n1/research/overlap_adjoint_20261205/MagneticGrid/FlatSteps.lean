import GridShifts
import XuGap.NativeSmoothBandGradient947

/-!
# Free spin array with the original four periodic Fourier variables
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI gammaCLM)
open XuGap.NativeSmoothBandSpin947
variable {n : ℕ} [NeZero n]

abbrev FlatSite (n : ℕ) := Fin 4 → ZMod n
abbrev FlatGrid (n : ℕ) [NeZero n] := Section (FlatSite n)

def flatSteps (n : ℕ) [NeZero n] : Directions (FlatGrid n) :=
  fun i => weightedStep (Equiv.addRight (coordinateStep i)) (fun _ => 1) (fun _ => norm_one)

theorem flat_apply (i : Fin 4) (u : FlatGrid n) (x : FlatSite n) :
    flatSteps n i u x = u (x+coordinateStep i) := by
  rw [flatSteps,weighted_apply,one_smul]
  rfl

theorem flat_back (i : Fin 4) (u : FlatGrid n) (x : FlatSite n) :
    (flatSteps n i).symm u x = u (x-coordinateStep i) := by
  rw [flatSteps,weighted_back,inv_one,one_smul]
  apply congrArg (asSite u)
  exact (sub_eq_add_neg _ _).symm

def mode (k : FlatSite n) : FlatGrid n →ₗ[ℂ] Spin where
  toFun u := transform (asSite u) k
  map_add' u v := by simp only [map_add,transform,Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' c v := by
    simp only [map_smul,transform,Pi.smul_apply,Finset.smul_sum,RingHom.id_apply]
    exact sum_congr rfl (fun _ _ => smul_comm _ _ _)

theorem mode_spin (k : FlatSite n) (f : Spin →L[ℂ] Spin) (u : FlatGrid n) :
    mode k (spinOp f u) = f (mode k u) := by
  change (∑ x, star (character k x) • f (u x)) = f (∑ x, star (character k x) • u x)
  rw [map_sum]
  simp only [map_smul]

theorem mode_step (k : FlatSite n) (i : Fin 4) (u : FlatGrid n) :
    mode k (flatSteps n i u) = ZMod.stdAddChar (k i) • mode k u := by
  have e : asSite (flatSteps n i u) = fun x => u (x+coordinateStep i) := funext (flat_apply i u)
  change transform (asSite _) k = _
  rw [e,transform_translate,character_coordinate]
  rfl

theorem mode_back (k : FlatSite n) (i : Fin 4) (u : FlatGrid n) :
    mode k ((flatSteps n i).symm u) = star (ZMod.stdAddChar (k i)) • mode k u := by
  have e : asSite ((flatSteps n i).symm u) = fun x => u (x + (-coordinateStep i)) := by
    funext x
    exact (flat_back i u x).trans (congrArg (asSite u) (sub_eq_add_neg x _))
  change transform (asSite _) k = _
  rw [e,transform_translate,←character_star,character_coordinate]
  rfl

theorem mode_norm (u : FlatGrid n) :
    (∑ k, ‖mode k u‖^2) = (n:ℝ)^4*‖u‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact transform_parseval (asSite u)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flat_apply
#print axioms XuGap.MagneticGrid.flat_back
#print axioms XuGap.MagneticGrid.mode_spin
#print axioms XuGap.MagneticGrid.mode_step
#print axioms XuGap.MagneticGrid.mode_back
#print axioms XuGap.MagneticGrid.mode_norm
