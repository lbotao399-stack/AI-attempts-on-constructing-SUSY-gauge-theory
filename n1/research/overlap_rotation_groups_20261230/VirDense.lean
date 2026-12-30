import VirImaginary
import OsFactor
import OsDense

/-!
# Descent of the imaginary shifts through all linear relations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type} {r : ℝ} {f : ι → ℝ → H} {F : ι → ℂ → H}

theorem total (k : Curves r f) :
    DenseRange (draw (fun i => f i 0)) := by
  change Dense (LinearMap.range (draw (fun i => f i 0)) : Set H)
  unfold draw
  rw [Finsupp.range_linearCombination]
  exact k.dense

theorem ext (k : Curves r f) {v w : H}
    (e : ∀ i, ⟪f i 0,v⟫_ℂ = ⟪f i 0,w⟫_ℂ) : v = w := by
  have j : innerSL ℂ v = innerSL ℂ w := by
    apply ContinuousLinearMap.ext_on k.dense
    rintro _ ⟨i,rfl⟩
    exact (inner_conj_symm _ _).symm.trans ((congrArg (starRingEnd ℂ) (e i)).trans
      (inner_conj_symm _ _))
  exact ext_inner_right ℂ (fun x => DFunLike.congr_fun j x)

theorem family [CompleteSpace H] (k : Curves r f) (a : Charts r f F) :
    ∃ W : ℝ → H →L[ℂ] H, ∀ t : ℝ, |t| < r/16 → ‖W t‖ ≤ 1 ∧
      ∀ i, W t (f i 0) = F i (line t) := by
  have e (t : ℝ) : ∃ A : H →L[ℂ] H, |t| < r/16 → ‖A‖ ≤ 1 ∧
      ∀ i, A (f i 0) = F i (line t) := by
    by_cases b : |t| < r/16
    · let q := draw (fun i => f i 0)
      let g := draw (fun i => F i (line t))
      have n (x) : ‖g x‖ ≤ ‖q x‖ := by
        have u : ⟪g x,g x⟫_ℂ = ⟪q x,q x⟫_ℂ := lift _ _ _ _ (gram k a b) x x
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),u,← norm_eq_sqrt_re_inner]
      obtain ⟨A,h,l⟩ := OsReflection.extend q g (total k) n
      refine ⟨A,fun _ => ⟨h,fun i => ?_⟩⟩
      simpa only [q,g,sample] using l (Finsupp.single i 1)
    · exact ⟨0,fun h => (b h).elim⟩
  choose W l using e
  exact ⟨W,l⟩

#print axioms VirtualRotation.total
#print axioms VirtualRotation.ext
#print axioms VirtualRotation.family
end VirtualRotation
