import D4Bridge.ColumnLimit

/-!
# Constructing the original local pair

Only one field has to be identified. All constants and both rapid
estimates of the pair come from the original array and one test.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    {C : ℝ} {p : ℕ} (he : ∀ i, 0 < e i) (hD : Raw S e D C p)

variable (f : SpaceTest) (F : ℕ → Module.End ℂ S.resolution.smooth)

include he hD in
theorem uncut_size (hF : Identifies S e D f F) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i v, ‖originalUncutColumn S e F m i v‖ ≤ A*‖v‖ := by
  obtain ⟨K,hK,h⟩ := uncut_rate S e D he hD f F hF m
  obtain ⟨B,hB⟩ := sample_size S e D hD f 0 m
  refine ⟨K+B,add_nonneg hK ((norm_nonneg _).trans (hB 0)),fun i v => ?_⟩
  have h₀ := h 0 i v
  simp only [Nat.cast_zero,add_zero,div_one] at h₀
  have x := (norm_add_le _ _).trans (add_le_add h₀
    ((sample S e D f 0 m i).le_of_opNorm_le (hB i) v))
  rwa [sub_add_cancel,← add_mul] at x

include he hD in
theorem uncut_tail (hF : Identifies S e D f F) (m : ℕ) (A : ℝ)
    (hA : ∀ i v, ‖originalUncutColumn S e F m i v‖ ≤ A*‖v‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n i : ℕ), ‖originalBoundedColumn S e F m A hA i -
      S.cut (e i*n) * originalBoundedColumn S e F m A hA i‖ ≤ K/(1+(n:ℝ)) := by
  obtain ⟨K,hK,h⟩ := uncut_rate S e D he hD f F hF m
  refine ⟨K,hK,fun n i =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)⟩
  have hn := h n i v
  rw [← hF] at hn
  exact hn

def realizedPair (he : ∀ i, 0 < e i) (hD : Raw S e D C p)
    (G : ℕ → Module.End ℂ S.resolution.smooth)
    (formal : ∀ (i : ℕ) (x y : S.resolution.smooth), ⟪(F i x:H),(y:H)⟫_ℂ = ⟪(x:H),(G i y:H)⟫_ℂ)
    (hF : Identifies S e D f F) : OriginalLocalPair S e (fun i => (he i).le) :=
  let a := raw_opposite S e D hD
  let b := identifies_adjoint S e D he f F hF G formal
  let size := uncut_size S e (opposite D) he a (conjugated f) G b 2
  let tail := uncut_tail S e (opposite D) he a (conjugated f) G b 2
    size.choose size.choose_spec.2
  { F := F
    G := G
    formal := formal
    hF := finite_size S e D hD f F hF
    hFt := finite_tail S e D he hD f F hF
    hG := finite_size S e (opposite D) a (conjugated f) G b
    hGt := finite_tail S e (opposite D) he a (conjugated f) G b
    p := p
    q := p
    hB := original_rows S e D f F he hD hF
    hD := original_rows S e (opposite D) (conjugated f) G he a b
    C := size.choose
    K := tail.choose
    C0 := size.choose_spec.1
    K0 := tail.choose_spec.1
    hC := size.choose_spec.2
    htail := tail.choose_spec.2 }

#print axioms XuGap.NativeSchwartz.uncut_size
#print axioms XuGap.NativeSchwartz.uncut_tail
#print axioms XuGap.NativeSchwartz.realizedPair
end XuGap.NativeSchwartz
