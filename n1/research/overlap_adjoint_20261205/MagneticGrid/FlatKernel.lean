import FullHaar
import FlatSteps
import KernelSum

/-!
# Identification of the full word with the original periodic free multiplier
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset
open XuGap.NativeFourier947 XuGap.NativeFourierParseval947 XuGap.NativeFourierGradient947
open XuGap.NativeSmoothBandGradient947
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaLI gammaCLM)
open XuGap.NativeSmoothBandSpin947
variable {n : ℕ} [NeZero n]
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeBandKernel (KOp)
open XuGap.NativeActualSmoothBand947 (smoothBandOperator)
open XuGap.NativeFourierInverse947 (transform_inverse)

theorem flat_move (s : Step) (v : FlatGrid n) (x : FlatSite n) :
    moveOne (flatSteps n) s v x = v (x+shiftResidue n (stepVector s)) := by
  rcases s with ⟨i,w⟩
  cases w
  · change (flatSteps n i).symm v x = _
    rw [flat_back]
    apply congrArg (asSite v)
    rw [sub_eq_add_neg]
    congr 1
    funext j
    by_cases h : j=i <;> simp [coordinateStep,shiftResidue,stepVector,h]
  · change flatSteps n i v x = _
    rw [flat_apply]
    apply congrArg (asSite v)
    congr 1
    funext j
    by_cases h : j=i <;> simp [coordinateStep,shiftResidue,stepVector,h]

theorem flat_ride (l : List Step) (v : FlatGrid n) (x : FlatSite n) :
    ride (flatSteps n) l v x = v (x+shiftResidue n (displacement stepVector l)) := by
  induction l generalizing x with
  | nil =>
    have e : shiftResidue n (displacement stepVector []) = 0 := by
      funext i
      simp [shiftResidue,displacement]
    rw [ride_nil,e,add_zero]
  | cons s l ih =>
    have e : shiftResidue n (displacement stepVector (s::l)) =
        shiftResidue n (stepVector s) + shiftResidue n (displacement stepVector l) := by
      funext i
      simp [shiftResidue,displacement]
    rw [ride_cons,flat_move,ih,e,add_assoc]

theorem mode_path (m : ℕ) (v : FlatGrid n) (k : FlatSite n) (z : Index) :
    mode k (spinPath (flatSteps n) m v z) =
      (character k (shiftResidue n z) • KOp m z) (mode k v) := by
  have a : asSite (ride (flatSteps n) (readPath z) v) = fun x => v (x+shiftResidue n z) := by
    funext x
    change ride (flatSteps n) (readPath z) v x = _
    rw [flat_ride,read_end]
  rw [spinPath,mode_spin,ContinuousLinearMap.smul_apply]
  change KOp m z (transform (asSite _) k) = _
  rw [a,transform_translate,map_smul]
  rfl

theorem mode_word (m : ℕ) (v : FlatGrid n) (k : FlatSite n) :
    mode k (fullWord (flatSteps n) m v) =
      smoothBandOperator m (centeredMomentum k) (mode k v) := by
  have a := (mode k).toContinuousLinearMap.hasSum (word_series (flatSteps n) m v)
  have b := (ContinuousLinearMap.apply ℂ Spin (mode k v)).hasSum (series_operator k m)
  change HasSum (fun z => mode k (spinPath (flatSteps n) m v z))
    (mode k (fullWord (flatSteps n) m v)) at a
  simp_rw [mode_path] at a
  exact a.unique b

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.flat_move
#print axioms XuGap.MagneticGrid.flat_ride
#print axioms XuGap.MagneticGrid.mode_path
#print axioms XuGap.MagneticGrid.mode_word
