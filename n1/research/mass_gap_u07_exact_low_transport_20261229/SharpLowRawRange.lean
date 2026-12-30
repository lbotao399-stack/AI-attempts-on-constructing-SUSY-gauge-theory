import XuGap.SharpLowRange
import XuGap.SharpLowRawPhysical

/-!
# Microscopic and retained sites in the same position space

Only nonzero path weights enter the range. Parallel transport and
the spin structures cost no additional position radius.
-/

noncomputable section
open XuGap.Sprint07 XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n k : ℕ} {A X : Type} [Fintype A] [PseudoMetricSpace X]
    (p : Site k → Site n × A → ℝ) (T : Site k → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b σ : ℝ) (s : Site n → X) (t : Site k → X) {r d : ℝ}
    (hp : ∀ y a, p y a ≠ 0 → dist (t y) (s a.1) ≤ r)
include hp

theorem path_support :
    Propagates (fun i => s i.1) (fun j => t j.1) r (retained p T b σ) := by
  intro j v hv
  have he : site j.1 (retained p T b σ v) = 0 := by
    rw [retained_site]
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : p j.1 a = 0
    · rw [h,Complex.ofReal_zero,zero_smul]
    · have h₁ : site a.1 v = 0 := by
        apply PiLp.ext
        intro i
        exact hv (a.1,i) (hp j.1 a h)
      rw [h₁,map_zero,smul_zero]
  exact congrArg (fun y : Fibre => y j.2) he

theorem raw_range (W : ℝ) (F : Fine n →ₗ[ℂ] Fine n) (j : ℕ)
    (hf : Propagates (fun i => s i.1) (fun i => s i.1) d F)
    (hr : 0 ≤ r) (hd : 0 ≤ d) :
    Propagates (fun i => t i.1) (fun i => s i.1)
      (r+j*(2*r+d)) (rawLift p T b W F (j+1)) ∧
    Propagates (fun i => s i.1) (fun i => s i.1)
      (r+j*(2*r+d)+r) (rawPath p T b F (j+1)) := by
  have h := path_support p T b 1 s t hp
  have hk := h.iteration hf hr hd j
  exact ⟨hk.scale _,hk.comp h⟩

#print axioms XuGap.SharpLow.path_support
#print axioms XuGap.SharpLow.raw_range

end XuGap.SharpLow
