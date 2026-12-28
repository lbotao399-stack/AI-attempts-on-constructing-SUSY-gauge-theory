import XuGap.LocalVariation
import XuGap.ActualBoundedCoreGraph

/-! Independently trust-zero pinned Lean4.19 concatenated replay with ActualBoundedCoreGraph: EXIT0, no warnings, allowed axioms only Dec28. The actual pair of limiting smooth bounded contractions has its own
singleton closed bounded core, hence no assumed global bounded-field net. -/
noncomputable section
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {S : Superalgebra D} {g : Grading D} {r K : ℝ}
    {A B : LocalReading S g r K} {z : ℂ}

def LocalReading.selfCore (B : LocalReading S g r K) : CoreField D where
  act := B.act
  back := B.act
  formal x y := B.symmetric x y

theorem WardPair.of_direct
    (hcomm : Commute A.act B.act)
    (hward : Commute A.act (oddDiff (S.spin z) B.act))
    (hderiv : Commute (oddDiff (S.spinP z) A.act) B.act) :
    WardPair A B z := by
  refine ⟨⟨{B.selfCore}, B.selfCore.observed_singleton_of_bounded
    S.dense B.op B.agrees,?_⟩,hderiv⟩
  intro F hF
  have h : F = B.selfCore := Set.mem_singleton_iff.mp hF
  subst F
  refine ⟨false, ?_, hcomm, ?_⟩
  · intro x
    change (B.act (g.core x) : H) = g.output false (B.act x)
    rw [show B.act (g.core x) = g.core (B.act x) from DFunLike.congr_fun B.even.eq x]
    rfl
  · simpa [LocalReading.selfCore,gradedDiff] using hward

#print axioms XuGap.LocalReading.selfCore
#print axioms XuGap.WardPair.of_direct
end XuGap
