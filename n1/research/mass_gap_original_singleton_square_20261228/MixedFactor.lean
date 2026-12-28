import XuGap.SingleRows
import XuGap.MixedExchange
import XuGap.DiagonalExpansion

/-!
# Exact product of ordered words from interleaved labels

Nothing is cancelled against a vacuum. The odd base case follows
from the independent sign change on just one of the two replicas.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I] [DecidableEq I] {N k : ℕ}

theorem mixed_pair_value (o : I ≃ Fin N) (hn : 0 < N)
    (u v : ReplicaProbe I) (l : List (ReplicaProbe I)) (A E : CBlock I) :
    let P := exteriorPair u.1 v.1
    let Q := exteriorPair u.2 v.2
    let F := markSeries o markMixed l
    markSeries o markMixed (u::v::l) (jointForm A E) =
    (F (jointForm (A+P) (E+Q)) - F (jointForm (A+P) E)) -
    (F (jointForm A (E+Q)) - F (jointForm A E)) := by
  dsimp only
  change markMixed u (markMixed v (markSeries o markMixed l)) _ = _
  rw [mixed_exchange (mixedSeries_exchange o hn l),wedgeStep,wedgeStep,wedgeStep,
    exterior_repL,exterior_repR,exterior_repR]

theorem mixed_factor (o : I ≃ Fin N) (hn : 0 < N) {m : ℕ} (hm : m*2 = N)
    (l : List (ReplicaProbe I)) (A E : CBlock I) (ha : Aᵀ = -A) (he : Eᵀ = -E) :
    markSeries o markMixed l (jointForm A E) =
      singleValue o A (l.map Prod.fst) * singleValue o E (l.map Prod.snd) := by
  match l with
  | [] => exact doubleProbe_vacuum o hn hm A E ha he
  | [u] =>
    change -Complex.I * wedgeStep (repL u.1) (repR u.2) (doubleProbe o) _ = _
    rw [mixed_mark_zero o hn hm,List.map_singleton,singleValue_one o hn hm,zero_mul,mul_zero]
  | u::v::l =>
    have ih := mixed_factor o hn hm l
    rw [mixed_pair_value o hn,List.map_cons,List.map_cons,List.map_cons,List.map_cons,
      singleValue_flip o hn A,singleValue_flip o hn E,
      ih _ _ (skew_increment ha _ _) (skew_increment he _ _),
      ih _ _ (skew_increment ha _ _) he,ih _ _ ha (skew_increment he _ _),ih _ _ ha he]
    ring

end XuGap

#print axioms XuGap.mixed_pair_value
#print axioms XuGap.mixed_factor
