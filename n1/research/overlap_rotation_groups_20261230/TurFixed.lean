import TurClaim
import VirEnd

/-!
# Every constant Euclidean rotation curve gives a fixed vector for the entire group
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric OsReflection VirtualRotation
namespace ConeRotation
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type} {r : ℝ} {f : ι → ℝ → H} {V : ℝ → H ≃ₗᵢ[ℂ] H}

theorem fixed (p : 0 < r) (a : Develops r f V) (i : ι) (v : H)
    (c : ∀ x, |x| ≤ r → f i x = v) (t : ℝ) : V t v = v := by
  have z : 0 < r/32 := by positivity
  obtain ⟨F,d,e,j⟩ := a.2.2.2 i
  have h (x : ℝ) (u : |x| < r/32) : V x v = v := by
    have f₀ : F 0 = v := by
      simpa using (e 0 (by rwa [abs_zero])).trans (c 0 (by simpa using p.le))
    have b : (0:ℂ) ∈ Tube (r/32) := by simpa [Tube] using z
    have n : ball (0:ℂ) (r/32) ⊆ Tube (r/32) :=
      fun y hy => (abs_re_le_norm y).trans_lt (mem_ball_zero_iff.mp hy)
    have h₀ : (0:ℂ) - x * I ∈ ball (0:ℂ) (r/32) := by simpa [mem_ball_zero_iff] using u
    rw [← f₀,← j 0 b x,f₀]
    apply ext_inner_left ℂ
    intro w
    refine LorentzReflect.uniqueness z
      ((innerSL ℂ w).differentiable.comp_differentiableOn (d.mono n))
      (differentiableOn_const ⟪w,v⟫_ℂ) ?_ h₀
    intro y hy
    change ⟪w,F y⟫_ℂ = _
    rw [e _ hy,c _ (by linarith)]
  obtain ⟨n,n₀,l⟩ := (small z t).exists
  have g (m : ℕ) : V (m*(t/n)) v = v := by
    induction m with
    | zero => rw [Nat.cast_zero,zero_mul,a.1]
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,a.2.1,h _ l,ih]
  simpa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr n₀.ne' : (n:ℝ) ≠ 0)] using g n

#print axioms ConeRotation.fixed
end ConeRotation
