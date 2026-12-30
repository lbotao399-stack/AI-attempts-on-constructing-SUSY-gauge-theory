import FdCutClaim
import GoT.Lib.Point

/-!
# A family of increasing smooth cutoffs with uniformly bounded derivatives
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

theorem unit_bump : ∃ f : Test, HasCompactSupport f ∧ ∀ x : E4, ‖x‖ ≤ 1 → f x = 1 := by
  let p : ContDiffBump (0 : E4) := ⟨1,2,by norm_num,by norm_num⟩
  have c : HasCompactSupport (fun x => (p x : ℂ)) :=
    p.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  have d : ContDiff ℝ ∞ (fun x => (p x : ℂ)) := Complex.ofRealCLM.contDiff.comp p.contDiff
  refine ⟨c.toSchwartzMap d,c,fun x h => ?_⟩
  change (p x : ℂ) = 1
  rw [p.one_of_mem_closedBall (show x ∈ Metric.closedBall (0 : E4) 1 from
    Metric.mem_closedBall.mpr (by rwa [dist_zero_right])),Complex.ofReal_one]

theorem cutoffs : ∃ u, UniformCut u := by
  obtain ⟨f,d,e⟩ := unit_bump
  let r (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have p (n) : 0 < r n := by unfold r; positivity
  let L (n) : E4 ≃L[ℝ] E4 := ContinuousLinearEquiv.smulLeft (Units.mk0 (r n) (p n).ne')
  let u (n) : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (L n) f
  refine ⟨u,(fun n => d.comp_homeomorph (L n).toHomeomorph),?_,?_⟩
  · intro n x h
    change f (r n • x) = 1
    apply e
    rw [norm_smul,Real.norm_of_nonneg (p n).le]
    exact (inv_mul_le_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mpr (by simpa using h.le)
  · intro i
    refine ⟨SchwartzMap.seminorm ℂ 0 i f,apply_nonneg _ _,fun n x => ?_⟩
    change ‖iteratedFDeriv ℝ i (fun y => f (r n • y)) x‖ ≤ _
    rw [iteratedFDeriv_comp_const_smul (r n) (f.smooth i),norm_smul,
      Real.norm_of_nonneg (pow_nonneg (p n).le i)]
    have q : r n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (p n).le q)).trans ?_
    simpa only [pow_zero,one_mul] using SchwartzMap.le_seminorm ℂ 0 i f (r n • x)

#print axioms FieldReconstruction.unit_bump
#print axioms FieldReconstruction.cutoffs
end FieldReconstruction
