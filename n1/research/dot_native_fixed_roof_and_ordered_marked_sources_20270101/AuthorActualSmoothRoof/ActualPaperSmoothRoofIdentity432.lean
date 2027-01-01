import ActualPaperCutoffOriginalSmoothComponents432
import YM.CF.Skye.Pine
namespace Paper
open YM YM.CF YM.CF.Cube YM.CF.Skye YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000
/-- Exact actual original fixed-threshold flags vanish on the support
of a fixed smooth cutoff radius r≤k. No shrinking UV threshold occurs. -/
theorem actualPaperSmoothRoofNoFlags432{n:Side}(r k:ℝ)(hr:0<r)(hrk:r≤k)
    (U:Config SU.group n)(hU:(∏p:Cell n,actualPaperNativeFaceCutoff432 r U p)≠0):
    flags k U=∅:=by
  have hp(p:Cell n):actualPaperNativeFaceCutoff432 r U p≠0:=
    fun h=>hU (Finset.prod_eq_zero (Finset.mem_univ p) h)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨p,_,hp'⟩:=(flags_spec k U x).mp hx
  have h:=actualPaperSmoothRadiusNativeSupport432 hr (faceValue U p) (hp p)
  exact (not_lt_of_ge ((h.le).trans hrk)) hp'
/-- Actual Roof.lamp forces the original Loom to be literally raw U on the
fixed cutoff support, and Roof.paid therefore gives actual raw Guard. No
comparison in rare bad sectors is needed since c is identically zero there
relative to the original fixed threshold k. -/
theorem actualPaperSmoothRoofIdentity432{N:Side}(r k e:ℝ)(n:ℕ)(hr:0<r)(hrk:r≤k)
    (T:Orbit N→Pane N)(hT:Roof N k e n T)(V:Orbit N)
    (hV:(∏p:Cell (More N),actualPaperNativeFaceCutoff432 r V.1 p)≠0):
    T V=V.1∧Guard V.1 e:=by
  have hF:=actualPaperSmoothRoofNoFlags432 r k hr hrk V.1 hV
  have he:T V=V.1:=by
    rcases V with ⟨U,t⟩
    funext i
    exact hT.lamp U t i (by simp [hF])
  exact ⟨he,he ▸ hT.paid V⟩
/-- Fixed radius chosen before all periods and all Roof instances, purely
from the fixed positive Robes.k threshold. The target cap .001 retained. -/
theorem actualPaperSmoothRoofUniformRadius432(k:ℝ)(hk:0<k):
    ∃r:ℝ,0<r∧r≤1/1000∧r≤k∧
      ∀(N:Side)(e:ℝ)(n:ℕ)(T:Orbit N→Pane N)(hT:Roof N k e n T)(V:Orbit N),
      (∏p:Cell (More N),actualPaperNativeFaceCutoff432 r V.1 p)≠0→
      T V=V.1∧Guard V.1 e:=by
  let r:=min k (1/1000)
  have hr:0<r:=lt_min hk (by norm_num)
  have hrk:r≤k:=min_le_left _ _
  exact ⟨r,hr,min_le_right _ _,hrk,fun N e n T hT V hV=>actualPaperSmoothRoofIdentity432 r k e n hr hrk T hT V hV⟩
/-- Weighted raw-vs-Loom comparison for ANY same finite field/read function.
No Fock-specific denominator, no assumptions when cutoff vanishes. -/
theorem actualPaperSmoothRoofWeighted432{N:Side}{E:Type*}[Zero E][SMulWithZero ℝ E]
    (r k e:ℝ)(n:ℕ)(hr:0<r)(hrk:r≤k)(T:Orbit N→Pane N)(hT:Roof N k e n T)
    (V:Orbit N)(F:Pane N→E):
    (∏p:Cell (More N),actualPaperNativeFaceCutoff432 r V.1 p) • F (T V)=
      (∏p:Cell (More N),actualPaperNativeFaceCutoff432 r V.1 p) • F V.1:=by
  by_cases h:(∏p:Cell (More N),actualPaperNativeFaceCutoff432 r V.1 p)=0
  · simp [h]
  · rw [(actualPaperSmoothRoofIdentity432 r k e n hr hrk T hT V h).1]
end
end Paper
#print axioms Paper.actualPaperSmoothRoofNoFlags432
#print axioms Paper.actualPaperSmoothRoofIdentity432
#print axioms Paper.actualPaperSmoothRoofUniformRadius432
#print axioms Paper.actualPaperSmoothRoofWeighted432
