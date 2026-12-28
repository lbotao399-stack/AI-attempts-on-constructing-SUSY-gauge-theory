import XuGap.MovingClover

/-!
# Every occurrence in a path contributes

This is a statement on lists of arbitrary length. Repeated visits,
backtracking and reversed links have their original multiplicities.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualMicroscopicRowsU01
open ActualU1AdjointAlgebraU01
variable {n : ℕ} [NeZero n] (l : Link n) (a : Fin 3) (V : Config n)

theorem generator_skew (a : Fin 3) : star (physicalGenerator a) = -physicalGenerator a := by
  simp [physicalGenerator,star_smul,colorBasis_skew]

omit [NeZero n] in
theorem reverse_link_derivative (e : Link n) :
    linkAction l a (fun U => star (fundamental (U e))) V =
      if e = l then -(star (fundamental (V e)) * physicalGenerator a) else 0 := by
  have h := (oneLink_regular l a (0,V) e).at_point.star.deriv
  change _ = star (linkAction l a (fun U => fundamental (U e)) V) at h
  rw [linkAction_fundamental] at h
  split_ifs at h ⊢
  · rw [Matrix.star_mul] at h
    simpa only [show linkGenerator a = physicalGenerator a from rfl,generator_skew,mul_neg] using h
  simpa only [star_zero] using h

def edgeSpeed (x : Site n) (s : Step) : Mat2 :=
  if s.2 then
    if (x,s.1) = l then physicalGenerator a * fundamental (V (x,s.1)) else 0
  else
    if (retreat x s.1,s.1) = l then
      -(star (fundamental (V (retreat x s.1,s.1))) * physicalGenerator a) else 0

theorem edge_derivative (x : Site n) (s : Step) :
    linkAction l a (fun U => edge U x s) V = edgeSpeed l a V x s := by
  unfold edge edgeSpeed
  split_ifs with hs he
  · exact (linkAction_fundamental l a _ V).trans (if_pos he)
  · exact (linkAction_fundamental l a _ V).trans (if_neg he)
  · exact (reverse_link_derivative l a V _).trans (if_pos (by assumption))
  · exact (reverse_link_derivative l a V _).trans (if_neg (by assumption))

def markedPath : Site n → List Step → Mat2
  | _, [] => 0
  | x, s :: ss =>
    edgeSpeed l a V x s * holonomy V (move x s) ss +
    edge V x s * markedPath (move x s) ss

theorem path_derivative (x : Site n) (ss : List Step) :
    linkAction l a (fun U => holonomy U x ss) V = markedPath l a V x ss := by
  induction ss generalizing x with
  | nil =>
    simp only [holonomy,markedPath]
    exact pathSpeed_const _
  | cons s ss ih =>
    simp only [holonomy,markedPath]
    have hd := pathSpeed_mul ((oneLink_regular l a).edgeTest (p := (0,V)) x s)
      ((oneLink_regular l a).pathTest (move x s) ss)
    rw [oneLink_zero] at hd
    rw [← edge_derivative,← ih]
    exact hd

end XuGap

#print axioms XuGap.generator_skew
#print axioms XuGap.reverse_link_derivative
#print axioms XuGap.edge_derivative
#print axioms XuGap.path_derivative
