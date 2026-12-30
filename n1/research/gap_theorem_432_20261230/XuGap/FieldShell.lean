import XuGap.AngularBoost
import XuGap.RadialShell

/-!
# Estimates on an admissible transfer patch, uniform over field families
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {P : ℝ → H →L[ℂ] H} {Ω : H}
    {S a b c d : ℝ} {A B : ℝ → ℝ → H →L[ℂ] H}

variable [CompleteSpace H] {χ : CompactTransfer} {v : Momentum}
    {R j K : ℝ} {F : ℝ → Momentum → H →L[ℂ] H}

structure TransferPatch (χ : CompactTransfer) (v : Momentum) (R : ℝ) : Prop where
  admissible : ∀ k ∈ tsupport χ.f, ⟪k,v⟫_ℝ ≠ 0
  pos : 0 < R
  bdd : ∀ k, χ.test k ≠ 0 → ‖k‖ ≤ R

theorem CompactTransfer.patch (g : CompactTransfer) (v : Momentum)
    (h : ∀ k ∈ tsupport g.f, ⟪k,v⟫_ℝ ≠ 0) :
    ∃ R, TransferPatch g v R := by
  obtain ⟨B,hb⟩ := g.compact.isBounded.subset_closedBall (0:Momentum)
  refine ⟨max B 1,h,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun k hk => ?_⟩
  have h' := hb (subset_closure (s := Function.support g.f) (show k ∈ _ from hk))
  rw [Metric.mem_closedBall,dist_zero_right] at h'
  exact h'.trans (le_max_left B 1)

structure EvenShellFamily (P : ℝ → H →L[ℂ] H) (Ω : H) (j K : ℝ) (v : Momentum)
    (F : ℝ → Momentum → H →L[ℂ] H) where
  regular : ∀ E, 0 < E → E ≤ 1 → RegularBand (F E)
  frame : ∀ E, 0 < E → E ≤ 1 → EvenDirection E j K v (F E)
  interior : TimelikeEven P Ω j v F

theorem TransferPatch.even_bound (p : TransferPatch χ v R) (j K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E s : ℝ}, 0 < E → E ≤ 1 → 0 < s →
      ∀ {X : Momentum → H →L[ℂ] H}, RegularBand X → EvenDirection E j K v X →
      ‖shellRead χ.test (s*E) X‖ ≤ C * E^(j+1) * √s := by
  obtain ⟨g,hd,hg⟩ := patch_divide χ v p.admissible
  refine ⟨|4 * oddPatchCost g K R|,abs_nonneg _,?_⟩
  intro E s he hu hs X hx a
  have h := even_boost_divided he hu (mul_pos hs he) p.pos hx a.mixed a.deriv a.boundQ
    a.boundBar a.innerQ a.innerBar hd (fun k hk => p.bdd k (hg k hk))
  rw [mul_div_cancel_right₀ s he.ne'] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity))

theorem EvenShellFamily.shell (p : TransferPatch χ v R)
    (u : EvenShellFamily P Ω j K v F) (S : ℝ) :
    ShellEstimate P Ω S (j+1) (1/2) (fun E s => shellRead χ.test (s*E) (F E)) := by
  obtain ⟨C,hc,h⟩ := p.even_bound (H := H) j K
  refine ⟨⟨C,hc,fun E he hu s hs _ => ?_⟩,fun _ hs _ =>
    u.interior.shell u.regular χ p.admissible hs⟩
  rw [← Real.sqrt_eq_rpow]
  exact h he hu hs (u.regular E he hu) (u.frame E he hu)

structure OddShellFamily (P : ℝ → H →L[ℂ] H) (Ω : H) (j K : ℝ)
    (F : ℝ → Momentum → H →L[ℂ] H) where
  regular : ∀ E, 0 < E → E ≤ 1 → RegularBand (F E)
  frame : ∀ E, 0 < E → E ≤ 1 → OddBoost E j K (F E)
  interior : TimelikeOdd P Ω j F

theorem OddShellFamily.shell (u : OddShellFamily P Ω j K F)
    {g : 𝓢(Momentum, ℂ)} (hr : 0 < R) (hb : ∀ k, g k ≠ 0 → ‖k‖ ≤ R) (S : ℝ) :
    ShellEstimate P Ω S (j+1) (3/2) (fun E s => shellRead g (s*E) (F E)) := by
  refine ⟨⟨|oddPatchCost g K R|,abs_nonneg _,fun E he hu s hs _ => ?_⟩,
    fun s _ _ => u.interior.shell u.regular g (fun E => s*E)⟩
  have h := (u.frame E he hu).bound he hu (mul_pos hs he) hr hb
  rw [mul_div_cancel_right₀ s he.ne'] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity))

end XuGap
