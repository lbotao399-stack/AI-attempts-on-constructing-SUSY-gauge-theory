import XuGap.ReplicaVacuum
import XuGap.LabelSplits

/-!
# Each diagonal mark chooses exactly one replica
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X I : Type*} {N : ℕ}

theorem two_list_sums {f g h k : X → ℂ} {c : ℂ} (eq : ∀ x,
    f x + g x = c * (h x - k x)) (l : List X) :
    (l.map f).sum + (l.map g).sum = c * ((l.map h).sum - (l.map k).sum) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [add_add_add_comm,eq,ih]
    ring

theorem skew_increment {A : CBlock I} (h : Aᵀ = -A) (u v : I → ℂ) :
    (A + exteriorPair u v)ᵀ = -(A + exteriorPair u v) := by
  rw [transpose_add,h,exterior_skew,neg_add]

variable [Fintype I] [DecidableEq I]

theorem diagonal_expand (o : I ≃ Fin N) (hn : 0 < N) {m : ℕ} (hm : m*2 = N)
    (p : X → ReplicaProbe I) (l : List X) (A E : CBlock I) (ha : Aᵀ = -A) (he : Eᵀ = -E) :
    markSeries o markDiagonal (l.map p) (jointForm A E) =
      ((divisions l).map (diagonalTerm o p A E)).sum := by
  induction l generalizing A E with
  | nil =>
    simp only [markSeries,List.map_nil,List.foldr_nil,doubleProbe_vacuum o hn hm A E ha he,
      divisions,List.map_cons,List.sum_cons,List.sum_nil,add_zero,diagonalTerm,
      probeValue,List.length_nil,pow_zero,one_mul,probeRows,blankWord]
  | cons x l ih =>
    have h : markSeries o markDiagonal ((x::l).map p) =
        markDiagonal (p x) (markSeries o markDiagonal (l.map p)) := rfl
    rw [h,markDiagonal,wedgeStep,wedgeStep,exterior_repL,exterior_repR,
        sub_sub_sub_cancel_right,ih _ _ (skew_increment ha _ _) he,
        ih _ _ ha (skew_increment he _ _),divisions,List.map_append,
        List.sum_append,List.map_map,List.map_map]
    exact (two_list_sums (fun d => diagonalTerm_step o hn p A E x d) (divisions l)).symm

end XuGap

#print axioms XuGap.two_list_sums
#print axioms XuGap.skew_increment
#print axioms XuGap.diagonal_expand
