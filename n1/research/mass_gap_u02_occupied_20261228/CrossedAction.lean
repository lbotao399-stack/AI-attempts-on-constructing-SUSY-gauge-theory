import XuGap.TwinRows
import XuGap.CrossedEvaluation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A cross-copy generator with zero bra and ket actions
-/

variable {I : Type} [Fintype I] (C : Matrix I I ℂ)

def cross (u v : Test I) : OnTwins I :=
  firstX C u * secondB v - firstB u * secondX C v

theorem cross_eval (u v : Test I) (F : Twins I) (a b : Bra I) :
    cross C u v F a b =
      F (remove u (parity a)) (centered C v b) -
        F (centered C u (parity a)) (remove v b) := by
  change F (parity (centered C u a)) (remove v b) -
    F (parity (remove u a)) (centered C v b) = _
  rw [parity_centered,parity_remove,map_neg,map_neg,LinearMap.neg_apply,
    LinearMap.neg_apply,neg_sub_neg]

theorem cross_vacuum (u v : Test I) (F : Twins I) :
    read (cross C u v F) = 0 := by
  rw [read_apply,cross_eval,parity_empty,remove_empty,remove_empty,map_zero,
    LinearMap.zero_apply,map_zero,sub_self]

variable {n : ℕ}

def generator (n : ℕ) : OnTwins (Slot n) :=
  ∑ i, cross charge (chir i) (unitRow i)

theorem generator_left (F : Twins (Slot n)) : read (generator n F) = 0 := by
  simp only [generator,LinearMap.sum_apply,map_sum,cross_vacuum,sum_const_zero]

theorem generator_right [NeZero n] {β : ℝ} {U : Config n} (ha : gaugeDensity β U ≠ 0) :
    generator n (double (original U)) = 0 := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro b
  simp only [generator,LinearMap.sum_apply,cross_eval,double_apply,sum_sub_distrib,
    LinearMap.zero_apply]
  exact sub_eq_zero.mpr (crossed_evaluation ha (parity a) b).symm

#print axioms XuGap.OriginalMeasure.Occupied.cross_eval
#print axioms XuGap.OriginalMeasure.Occupied.cross_vacuum
#print axioms XuGap.OriginalMeasure.Occupied.generator_left
#print axioms XuGap.OriginalMeasure.Occupied.generator_right

end XuGap.OriginalMeasure.Occupied
