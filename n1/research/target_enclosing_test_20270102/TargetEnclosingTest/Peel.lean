import TargetEnclosingTest.Mass

/-! Localize once by a nonnegative real bump. The residual has lost a neighborhood, with exact additivity of the absolute mass even for complex tests. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
open MeasureTheory
def disk (u : E4) {s : ℝ} (h : 0 < s) : ContDiffBump u :=
  ⟨s/2,s,by positivity,by linarith⟩

variable (u : E4) {s : ℝ} (h : 0 < s) {f : Tst} (q : HasCompactSupport f)

def part : Tst :=
  (q.mul_left (f := fun y => (disk u h y : ℂ))).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp (disk u h).contDiff).mul (f.smooth ⊤))

theorem read_part (y : E4) : part u h q y = (disk u h y : ℂ) * f y := rfl

theorem part_support : tsupport (part u h q) ⊆ Metric.closedBall u s := by
  refine (tsupport_mul_subset_left (f := fun y => (disk u h y : ℂ)) (g := f)).trans ?_
  exact (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero _).trans
    (disk u h).tsupport_eq.subset

theorem remove_support :
    tsupport (f - part u h q) ⊆ tsupport f \ Metric.ball u (s/2) := by
  apply closure_minimal _ ((isClosed_tsupport f).sdiff Metric.isOpen_ball)
  intro y b
  change f y - _ ≠ 0 at b
  rw [read_part] at b
  refine ⟨subset_closure (show y ∈ Function.support f from
    fun e => b (by rw [e,mul_zero,sub_zero])),fun e => ?_⟩
  have m : disk u h y = 1 := (disk u h).one_of_mem_closedBall (Metric.ball_subset_closedBall e)
  exact b (by rw [m,Complex.ofReal_one,one_mul,sub_self])

theorem part_mass :
    (∫ y, ‖part u h q y‖) + (∫ y, ‖(f - part u h q) y‖) = ∫ y, ‖f y‖ := by
  rw [← integral_add (part u h q).integrable.norm (f-part u h q).integrable.norm]
  apply integral_congr_ae
  filter_upwards with y
  change ‖part u h q y‖ + ‖f y - part u h q y‖ = _
  rw [read_part,← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (disk u h).nonneg,
    Real.norm_of_nonneg (sub_nonneg.mpr (disk u h).le_one)]
  ring

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.disk
#print axioms TargetEnclosingTest.part
#print axioms TargetEnclosingTest.read_part
#print axioms TargetEnclosingTest.part_support
#print axioms TargetEnclosingTest.remove_support
#print axioms TargetEnclosingTest.part_mass
