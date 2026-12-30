import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The actual altered hard-two top coordinate is z + C(z), not the
old Wilson bare shift. This supplies the exact source inverse on its
actual complex band given the holomorphic complete top shift bound. -/
noncomputable section
open Set Metric Function
open scoped NNReal
namespace Paper.Step13TopInverse

theorem actual_top_inverse (target : ℂ) (C : ℂ → ℂ) (A : ℝ) (hA : 0<A)
    (hbound : ∀ z∈closedBall target (2*A),‖C z‖≤A)
    (hlip : ∀ z∈closedBall target (2*A),∀ w∈closedBall target (2*A),
      ‖C z-C w‖≤(1/4:ℝ)*‖z-w‖) :
    ∃! z, z∈closedBall target (2*A) ∧ z+C z=target := by
  let S := closedBall target (2*A)
  have hcl : IsClosed S := isClosed_closedBall
  letI : CompleteSpace S := hcl.completeSpace_coe
  have ht : target∈S := mem_closedBall_self (by positivity)
  letI : Nonempty S := ⟨⟨target,ht⟩⟩
  have hm (z : S) : target-C z.val∈S := by
    change dist (target-C z.val) target≤2*A
    rw [dist_eq_norm]
    have he : target-C z.val-target= -C z.val := by ring
    rw [he,norm_neg]
    exact (hbound z.val z.property).trans (by linarith)
  let f : S → S := fun z => ⟨target-C z.val,hm z⟩
  have hcon : ContractingWith (1/4:ℝ≥0) f := by
    refine ⟨by exact_mod_cast (show (1/4:ℝ)<1 by norm_num),LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    change dist (target-C z.val) (target-C w.val)≤_ * dist z.val w.val
    rw [dist_eq_norm,dist_eq_norm]
    norm_num
    rw [norm_sub_rev]
    exact hlip z.val z.property w.val w.property
  let p := ContractingWith.fixedPoint f hcon
  have hp : f p=p := hcon.fixedPoint_isFixedPt.eq
  have hpe : target-C p.val=p.val := congrArg Subtype.val hp
  refine ⟨p.val,⟨p.property,by linear_combination -hpe⟩,?_⟩
  intro z hz
  have hz' : IsFixedPt f (⟨z,hz.1⟩:S) := Subtype.ext (by
    change target-C z=z
    linear_combination -hz.2)
  exact congrArg Subtype.val (hcon.fixedPoint_unique hz')

theorem actual_top_real_positive (target : ℂ) (C : ℂ → ℂ) (A : ℝ) (hA : 0<A)
    (hbound : ∀ z∈closedBall target (2*A),‖C z‖≤A)
    (hlip : ∀ z∈closedBall target (2*A),∀ w∈closedBall target (2*A),
      ‖C z-C w‖≤(1/4:ℝ)*‖z-w‖)
    (ht : star target=target) (hc : ∀ z,C (star z)=star (C z))
    (hpos : 2*A<target.re) :
    ∃ z, z+C z=target ∧ z.im=0 ∧ 0<z.re := by
  obtain ⟨z,hz,hu⟩ := actual_top_inverse target C A hA hbound hlip
  have hs : star z∈closedBall target (2*A) := by
    rw [mem_closedBall,dist_eq_norm,←ht,←star_sub,norm_star]
    simpa [mem_closedBall,dist_eq_norm] using hz.1
  have hsc : star z+C (star z)=target := by rw [hc,←star_add,hz.2,ht]
  have hsz : star z=z := hu _ ⟨hs,hsc⟩
  have him := congrArg Complex.im hsz
  change -z.im=z.im at him
  have hnorm : ‖z-target‖≤2*A := by simpa [mem_closedBall,dist_eq_norm] using hz.1
  have hre : |(z-target).re|≤‖z-target‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re] at hre
  have : -(2*A)≤z.re-target.re := (abs_le.mp (hre.trans hnorm)).1
  exact ⟨z,hz.2,by linarith,by linarith⟩
end Paper.Step13TopInverse

#print axioms Paper.Step13TopInverse.actual_top_inverse
#print axioms Paper.Step13TopInverse.actual_top_real_positive
