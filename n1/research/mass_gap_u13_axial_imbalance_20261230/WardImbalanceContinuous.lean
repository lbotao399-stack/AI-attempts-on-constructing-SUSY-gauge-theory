import XuGap.WardImbalanceWeight

/-!
# Continuity of the ordered polynomial in spatially constant masses
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
open XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardImbalance

variable {n : ℕ} [NeZero n]

variable (U : Config n)

theorem value_cont {X : Type*} [TopologicalSpace X] {a b t : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) (ht : Continuous t) :
    Continuous fun s => value U (a s) (b s) (t s) := by
  have hr : Continuous fun s => source n (a s) (b s) :=
    (weighted_cont chir).comp (ha.prodMk hb)
  have hx : Continuous fun s => leftFactor (half n) (source n (a s) (b s)) :=
    continuous_const.sub (continuous_const.mul hr)
  have hy : Continuous fun s => rightFactor (half n) (source n (a s) (b s)) :=
    continuous_const.sub (continuous_const.mul hr)
  have hd : Continuous fun s => current U (a s) (b s) (t s) :=
    continuous_const.mul
      (continuous_const.sub (ht.smul ((hx.mul continuous_const).mul hy)))
  refine orderedWord_continuous (slotCount n) 0
    (fun s => orderedMatrix (current U (a s) (b s) (t s))) (fun _ j => Fin.elim0 j)
    ?_ continuous_const
  apply continuous_matrix
  intro i j
  exact (continuous_apply _).comp ((continuous_apply _).comp hd)

theorem weight_cont {X : Type*} [TopologicalSpace X] {a b : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous fun s => weight U (a s) (b s) := value_cont U ha hb continuous_const

#print axioms XuGap.WardImbalance.value_cont
#print axioms XuGap.WardImbalance.weight_cont

end XuGap.WardImbalance
