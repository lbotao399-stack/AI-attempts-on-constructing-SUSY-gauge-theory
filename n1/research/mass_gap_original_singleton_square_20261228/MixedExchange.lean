import XuGap.ExteriorExchange

/-!
# Two successive mixed marks are pure differences on opposite replicas
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*}

def markMixed (p : ReplicaProbe I) (F : ReplicaTest I) : ReplicaTest I :=
  fun A => -Complex.I * wedgeStep (repL p.1) (repR p.2) F A

theorem mixed_exchange {F : ReplicaTest I} (hf : exteriorExchange F)
    (u v : ReplicaProbe I) (M : CBlock (I ⊕ I)) :
    markMixed u (markMixed v F) M =
    wedgeStep (repL u.1) (repL v.1) (wedgeStep (repR u.2) (repR v.2) F) M := by
  have h : markMixed u (markMixed v F) M =
      -wedgeStep (repL u.1) (repR u.2) (wedgeStep (repL v.1) (repR v.2) F) M := by
    unfold markMixed wedgeStep
    simp only [← mul_sub,← mul_assoc,neg_mul_neg,Complex.I_mul_I,neg_one_mul]
  rw [h,hf,neg_neg]

theorem mixedSeries_exchange [Fintype I] [DecidableEq I] {N : ℕ}
    (o : I ≃ Fin N) (hn : 0 < N) (l : List (ReplicaProbe I)) :
    exteriorExchange (markSeries o markMixed l) := by
  unfold markSeries
  induction l with
  | nil => exact doubleProbe_exchange o hn
  | cons p _ ih => exact ih.step _ _

end XuGap

#print axioms XuGap.mixed_exchange
#print axioms XuGap.mixedSeries_exchange
