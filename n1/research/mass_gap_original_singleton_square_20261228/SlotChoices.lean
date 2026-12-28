import XuGap.MixedFactor

/-!
# Binary choices of a row and its partner

Take one entry from each label, including repeated labels.
The second row supplied to the mixed operator is always the
antilinear partner of the chosen row.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I X : Type*} {N : ℕ}

def slotChoices (p : X → ReplicaProbe I) : List X → List (List (I → ℂ))
  | [] => [[]]
  | x :: l =>
      (slotChoices p l).map (List.cons (p x).1) ++ (slotChoices p l).map (List.cons (p x).2)

theorem slotChoices_num (p : X → ReplicaProbe I) (l : List X) :
    (slotChoices p l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [slotChoices,List.length_append,List.length_map,List.length_map,
      ih,List.length_cons,pow_succ,mul_two]

theorem cross_mixed {F : ReplicaTest I} (hf : exteriorResponse F)
    (p : ReplicaProbe I) (M : CBlock (I ⊕ I)) :
    markCross p F M = markMixed p F M + markMixed (p.2,-p.1) F M := by
  rw [markCross,markMixed,markMixed,repR_neg,hf.neg_right]
  ring

theorem mixed_on_sum {F : ReplicaTest I} {l : List X} {G : X → ReplicaTest I}
    (h : ∀ M, F M = (l.map fun x => G x M).sum)
    (p : ReplicaProbe I) (M : CBlock (I ⊕ I)) :
    markMixed p F M = (l.map fun x => markMixed p (G x) M).sum := by
  rw [markMixed,wedgeStep,h,h]
  clear h
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih,markMixed,wedgeStep]
    ring

def markWith (q : (I → ℂ) → (I → ℂ)) (v : I → ℂ) : ReplicaProbe I := (v,q v)

theorem cross_expand [Fintype I] [DecidableEq I] (o : I ≃ Fin N) (hn : 0 < N)
    (p : X → ReplicaProbe I) (q : (I → ℂ) → (I → ℂ))
    (hq : ∀ x, q (p x).1 = (p x).2) (hqq : ∀ x, q (p x).2 = -(p x).1)
    (l : List X) (M : CBlock (I ⊕ I)) :
    markSeries o markCross (l.map p) M =
    ((slotChoices p l).map fun b => markSeries o markMixed (b.map (markWith q)) M).sum := by
  induction l generalizing M with
  | nil => simp [markSeries,slotChoices]
  | cons x l ih =>
    have h1 : p x = markWith q (p x).1 := by simp [markWith,hq]
    have h2 : ((p x).2,-(p x).1) = markWith q (p x).2 := by simp [markWith,hqq]
    change markCross (p x) (markSeries o markCross (l.map p)) M = _
    rw [cross_mixed (cross_response o hn _),mixed_on_sum ih,mixed_on_sum ih,
      slotChoices,List.map_append,List.sum_append,List.map_map,List.map_map,h2]
    congr 1
    exact congrArg List.sum (List.map_congr_left (fun b _ =>
      congrArg (fun a => markMixed a (markSeries o markMixed (b.map (markWith q))) M) h1))

end XuGap

#print axioms XuGap.slotChoices_num
#print axioms XuGap.cross_mixed
#print axioms XuGap.mixed_on_sum
#print axioms XuGap.cross_expand
