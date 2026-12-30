import XuGap.SeaSequence
import XuGap.SeaOriginal

/-!
# Compare the cutoff reading to the original undivided integral

The order is the physical order on both sides. In particular an odd
number of reversed pairs changes neither which word is tested nor
the sign of the difference in the comparison.
-/

noncomputable section
open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Window
namespace XuGap.Measured.Sea

attribute [local instance] Trial.nz Trial.space

variable {I : Type} [Fintype I] (t : Trial I) (l : List I) (v : t.Ω → ℂ)

def Trial.filtered :=
  reversal ℂ l.length * ∫ z, v z * (t.S.draw z).low (t.S.showAt z) l ∂t.S.μ

theorem Trial.gap :
    t.filtered l v - t.S.original l v =
      reversal ℂ l.length * ((t.stage l).after v - (t.stage l).before v) := by
  rw [t.S.exact,mul_sub]
  rfl

theorem Trial.exists_integrals (h : t.S.Prepared t.p) (hd : t.p.δ ≤ 1)
    (hv : AEMeasurable v t.S.μ) (hu : ∀ᵐ z ∂t.S.μ, ‖v z‖ ≤ 1) :
    Integrable (fun z => (gaugeDensity t.S.β (t.S.D.link z):ℂ) * (v z * t.S.raw z l))
      t.S.D.base ∧
    Integrable (fun z => v z * (t.S.draw z).low (t.S.showAt z) l) t.S.μ :=
  ⟨h.integrable l v hv hu,(Stage.test_bound (h.valid hd l) (h.test l v hv hu)).2.1⟩

variable {θ : ℝ} {T : ℕ → Trial I} {l} (h : Estimates θ T l)
    (w : ∀ k, (T k).Ω → ℂ)
    (hw : ∀ᶠ k in atTop, AEMeasurable (w k) (T k).S.μ ∧
      ∀ᵐ z ∂(T k).S.μ, ‖w k z‖ ≤ 1)
include h hw

theorem Estimates.original :
    Tendsto (fun k => (T k).filtered l (w k) - (T k).S.original l (w k)) atTop (𝓝 0) := by
  simp only [Trial.gap]
  simpa only [mul_zero] using (h.test w hw).const_mul (reversal ℂ l.length)

theorem Estimates.same_limit {c : ℂ}
    (hc : Tendsto (fun k => (T k).S.original l (w k)) atTop (𝓝 c)) :
    Tendsto (fun k => (T k).filtered l (w k)) atTop (𝓝 c) := by
  simpa only [sub_add_cancel,zero_add] using (h.original w hw).add hc

#print axioms XuGap.Measured.Sea.Trial.filtered
#print axioms XuGap.Measured.Sea.Trial.gap
#print axioms XuGap.Measured.Sea.Trial.exists_integrals
#print axioms XuGap.Measured.Sea.Estimates.original
#print axioms XuGap.Measured.Sea.Estimates.same_limit

end XuGap.Measured.Sea
