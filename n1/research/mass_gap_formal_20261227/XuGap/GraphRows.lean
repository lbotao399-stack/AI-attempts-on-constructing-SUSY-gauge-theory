import XuGap.OperatorLocality

/-!
# The four bounded entries of the graph projection determine the graph
-/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap Set
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : FieldGraph H)


def graphFirst (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    GraphSpace H →L[ℂ] H :=
  (fst ℂ H H).comp (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

def FieldGraph.blockIn : H →L[ℂ] H :=
  (graphFirst H).comp ((S.proj 1).comp (graphIn H))

def FieldGraph.blockOut : H →L[ℂ] H :=
  (graphFirst H).comp ((S.proj 1).comp (graphOut H))

theorem FieldGraph.split_first {x y : H} (h : S.Rel x y) :
    S.blockIn x + S.blockOut y = x := by
  have a := congrArg (fun u : GraphSpace H => u.fst)
    (S.proj_fix 1 _ (S.scaled_pair h 1))
  rw [Complex.ofReal_one,one_smul,map_add] at a
  change S.blockIn x + S.blockOut y = x + 0 at a
  rwa [add_zero] at a

theorem FieldGraph.rows (x y : H) :
    S.Rel (S.blockIn x + S.blockOut y) (S.approx 1 x + S.effect 1 y) := by
  let a := S.proj 1 (graphPair x 0)
  let b := S.proj 1 (graphPair 0 y)
  have e : a + b ∈ S.scaledGraph 1 :=
    (S.scaledGraph 1).add_mem (S.proj_mem 1 _) (S.proj_mem 1 _)
  change S.Rel (a.fst + b.fst) (((1:ℝ):ℂ) • (a.snd + b.snd)) at e
  rw [S.approx_apply,Complex.ofReal_one,one_smul]
  rwa [Complex.ofReal_one,one_smul] at e

theorem FieldGraph.stable_of_rows (U : H →L[ℂ] H)
    (a : Commute U S.blockIn) (b : Commute U S.blockOut)
    (c : Commute U (S.approx 1)) (d : Commute U (S.effect 1)) : S.Stable U U := by
  intro x y h
  have e := S.rows (U x) (U y)
  simp only [← ContinuousLinearMap.mul_apply,← a.eq,← b.eq,← c.eq,← d.eq] at e
  simp only [ContinuousLinearMap.mul_apply,← map_add,S.split_first h,S.split h] at e
  exact e

#print axioms XuGap.FieldGraph.split_first
#print axioms XuGap.FieldGraph.rows
#print axioms XuGap.FieldGraph.stable_of_rows

end XuGap
