import ConeTarget
import ConeExtend
import ConeCell
import OddSplit

/-!
# From the numerical range to the support of every translation symbol
-/
noncomputable section
open scoped ComplexOrder ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace SUSYCone
variable {T : Theory}

open Band PoincareRep Set

theorem local_zero (T : Theory) {S : Set E4} (k : IsClosed S) (n : Numerical T S)
    {p : E4} (h : p ∉ S) :
    ∃ U : Set E4, IsOpen U ∧ p ∈ U ∧
      ∀ f : Test, HasCompactSupport f → tsupport f ⊆ U → ∀ v, smear T.U (ofSym f) v = 0 := by
  obtain ⟨r,e,b⟩ := Metric.isOpen_iff.mp k.isOpen_compl p h
  have i : 0 < r/3 := by positivity
  refine ⟨Metric.ball p (r/3),Metric.isOpen_ball,Metric.mem_ball_self i,fun f cf s v => ?_⟩
  by_contra nz
  obtain ⟨w,u,d⟩ := small_cell T f cf i s v nz
  exact (b (show mean T w ∈ Metric.ball p r from Metric.mem_ball.mpr (by linarith))) (n w u)

theorem support : Support := by
  intro T S k n
  apply remove_tail
  intro f cf d
  let P := fun g : Test => ∀ v, smear T.U (ofSym g) v = 0
  have a (g h : Test) (i : P g) (j : P h) : P (g+h) := by
    intro v
    rw [add_inv, smear_add,i v,j v,add_zero]
  have z : P 0 := by
    intro v
    have eq := add_inv 0 0
    rw [zero_add] at eq
    have m := (smear_add T.U (ofSym 0) (ofSym 0) v)
    rw [← eq] at m
    exact add_left_cancel (show smear T.U (ofSym 0) v + smear T.U (ofSym 0) v =
      smear T.U (ofSym 0) v + 0 by rw [add_zero];exact m.symm)
  obtain ⟨_,_,l,b⟩ := OddLocal.glue P z a cf fun p hp =>
    local_zero T k n (Set.disjoint_left.mp d hp)
  exact b f cf l

#print axioms SUSYCone.local_zero
#print axioms SUSYCone.support
end SUSYCone
