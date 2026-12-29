import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace XuGap
noncomputable section
/-- Original Limits §4 one-axis chessboard maximum argument. Score
is the absolute normalized actual read. A nonconstant maximizing run
can be lengthened via one of the original reflection fills; score
of the other reflected half enters the Cauchy-Schwarz bound. -/
theorem actualShortChessMaximum {A:Type} [Fintype A]
    (score:A→ℝ) (run:A→Nat) (constant:A→Prop) (R L:A→A)
    (h0:∀ a,0≤score a) (hc:∀ a,constant a→score a≤1)
    (hCS:∀ a,(score a)^2≤score (R a)*score (L a))
    (hRun:∀ a,¬constant a → run a<run (R a)) (a:A):
    score a≤1:=by
  classical
  obtain ⟨x,_,hx⟩:=Finset.exists_max_image (Finset.univ:Finset A) score ⟨a,Finset.mem_univ _⟩
  let S:=Finset.univ.filter (fun y:A=>score y=score x)
  have hxS:x∈S:=by simp [S]
  obtain ⟨y,hy,hyMax⟩:=Finset.exists_max_image S run ⟨x,hxS⟩
  have hyEq:score y=score x:=(Finset.mem_filter.mp hy).2
  have hY:∀ z,score z≤score y:=fun z=>by rw [hyEq];exact hx z (Finset.mem_univ _)
  by_contra! h
  have hpos:0<score y:=by linarith [hY a]
  have hny:¬constant y:=fun hC=>by linarith [hc y hC,hY a]
  have hR:score (R y)=score y:=by
    apply le_antisymm (hY _)
    by_contra! hlt
    have ht:score (R y)*score (L y)≤score (R y)*score y:=
      mul_le_mul_of_nonneg_left (hY _) (h0 _)
    have hlt':score (R y)*score y<score y*score y:=
      mul_lt_mul_of_pos_right hlt hpos
    nlinarith [hCS y]
  have hRS:R y∈S:=by simp [S,hR,hyEq]
  exact (not_lt_of_ge (hyMax _ hRS)) (hRun y hny)
#print axioms actualShortChessMaximum
end
end XuGap
