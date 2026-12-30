import VirDense

/-!
# Local addition of imaginary rotation parameters on the entire completion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric LocalHankel
namespace VirtualRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type} {r : ℝ} {f : ι → ℝ → H} {F : ι → ℂ → H}
variable {W : ℝ → H →L[ℂ] H}

def Acts (r : ℝ) (f : ι → ℝ → H) (F : ι → ℂ → H) (W : ℝ → H →L[ℂ] H) : Prop :=
  ∀ t : ℝ, |t| < r/16 → ‖W t‖ ≤ 1 ∧ ∀ i, W t (f i 0) = F i (line t)

theorem inverse_pair (k : Curves r f) (a : Charts r f F) (m : Acts r f F W)
    (i : ι) {t : ℝ} (h : |t| < r/16) (v : H) :
    ⟪f i 0,W t v⟫_ℂ = ⟪F i (line (-t)),v⟫_ℂ := by
  have q : (innerSL ℂ (f i 0)).comp (W t) = innerSL ℂ (F i (line (-t))) := by
    apply ContinuousLinearMap.ext_on k.dense
    rintro _ ⟨j,rfl⟩
    change ⟪f i 0,W t (f j 0)⟫_ℂ = ⟪F i (line (-t)),f j 0⟫_ℂ
    rw [(m t h).2, ← origin k a j]
    have y := imaginary k a i j (s := -t) (t := 0) (by rwa [abs_neg])
      (by rw [abs_zero];exact div_pos k.pos (by norm_num))
    rw [show line 0 = 0 by simp [line],zero_sub,neg_neg] at y
    exact y.symm
  exact DFunLike.congr_fun q v

theorem law (k : Curves r f) (a : Charts r f F) (m : Acts r f F W) :
    Subdivision (r/16) W := by
  have p : 0 < r/16 := div_pos k.pos (by norm_num)
  refine ⟨p,?_,?_⟩
  · apply ContinuousLinearMap.ext_on k.dense
    rintro _ ⟨i,rfl⟩
    rw [(m 0 (by rwa [abs_zero])).2,show line 0 = 0 by simp [line],origin k a]
    rfl
  · intro s t u v w
    apply ContinuousLinearMap.ext_on k.dense
    rintro _ ⟨j,rfl⟩
    apply VirtualRotation.ext k
    intro i
    rw [ContinuousLinearMap.mul_apply,inverse_pair k a m i u,(m t v).2,(m _ w).2,
      imaginary k a i j (by rwa [abs_neg]) v,sub_neg_eq_add,add_comm t s]

#print axioms VirtualRotation.Acts
#print axioms VirtualRotation.inverse_pair
#print axioms VirtualRotation.law
end VirtualRotation
