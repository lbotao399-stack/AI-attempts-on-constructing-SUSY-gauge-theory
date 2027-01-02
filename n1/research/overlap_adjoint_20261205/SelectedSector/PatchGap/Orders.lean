import PatchGap.Letters
import PatchGap.Reverse
import PatchGap.Attain

/-! Fixed directed pair paths on one frame patch, with an explicit reversal permutation of the physical order labels. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]

structure Fan (n : ℕ) [NeZero n] (S J : Type) [Fintype J] where
  site : S → Site n
  route : S → S → J → List Step
  w : J → ℝ
  nn : ∀ j, 0 ≤ w j
  total : ∑ j, w j = 1
  ends : ∀ x y j, endSigned (site x) (route x y j) = site y
  rev : J ≃ J
  perm : ∀ j, w (rev j) = w j
  back : ∀ x y j, letters (site y) (route y x (rev j)) =
    inverseWord (letters (site x) (route x y j))

variable (f : Fan n S J) (V : Config n) (z : Coordinate n)

def Fan.list (x y : S) (j : J) := letters (f.site x) (f.route x y j)
def Fan.inputs (V : Config n) := aggregate f.w (fun x y j => word V (f.list x y j))
def Fan.variation (V : Config n) (z : Coordinate n) : Pairs S :=
  fun x y => ∑ j, f.w j • linear V z (f.list x y j)

omit [Fintype S] in
theorem Fan.paired : paired (f.inputs V) := by
  refine pair_order f.rev f.perm ?_
  intro x y j
  rw [list,f.back,word_reverse]
  rfl

omit [Fintype S] in
theorem Fan.origin : f.inputs 1 = 0 := by
  funext x y
  simp only [inputs,aggregate,flat_word,← Finset.sum_smul,f.total,one_smul,sub_self,
    Pi.zero_apply]

theorem Fan.line :
    HasDerivAt (fun t => f.inputs (vary V z t)) (f.variation V z) 0 := by
  refine hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => ?_
  exact (HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (word_deriv V z (f.list x y j)).const_smul (f.w j))).sub_const 1

theorem Fan.response (r x : S) (c : Fin 3) :
    -forcing r (f.variation 1 z) x c =
      frameResponse f.site f.route f.w (spike c z) x -
      frameResponse f.site f.route f.w (spike c z) r := by
  simp only [forcing,variation,map_sum,map_smul,smul_eq_mul,list,flat_signed,
    frameResponse,Finset.sum_sub_distrib]
  ring

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Fan
#print axioms XuGap.PatchGap.Fan.list
#print axioms XuGap.PatchGap.Fan.inputs
#print axioms XuGap.PatchGap.Fan.variation
#print axioms XuGap.PatchGap.Fan.paired
#print axioms XuGap.PatchGap.Fan.origin
#print axioms XuGap.PatchGap.Fan.line
#print axioms XuGap.PatchGap.Fan.response
