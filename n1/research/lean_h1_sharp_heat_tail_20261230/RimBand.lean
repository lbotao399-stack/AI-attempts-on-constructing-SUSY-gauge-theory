import RimSlice

/-!
# Exact measure class on the whole requested interval
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

theorem support {s : Set ℝ} (hs : MeasurableSet s) {e h : ℝ} {b : ℕ → ℝ}
    (d : ∀ n, b n ≤ h) (h0 : b 0 = h) :
    mix e b s = 0 ↔ volume (s ∩ Ioc e (e+h)) = 0 := by
  constructor
  · intro hz
    have x : part e (b 0) 0 s = 0 := le_bot_iff.mp (by
      simpa only [hz] using (show part e (b 0) 0 s ≤ mix e b s from
        (Measure.le_sum (fun n => part e (b n) n) 0) s))
    rw [part_apply hs, h0] at x
    exact (mul_eq_zero.mp x).resolve_left
      (mul_ne_zero (weight_pos 0).ne' (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
  · intro hz
    rw [mix,Measure.sum_apply _ hs]
    apply ENNReal.tsum_eq_zero.mpr
    intro n
    have i : s ∩ Ioc e (e+b n) ⊆ s ∩ Ioc e (e+h) := by
      exact fun x hx => ⟨hx.1,hx.2.1,hx.2.2.trans (add_le_add_left (d n) e)⟩
    rw [part_apply hs,measure_mono_null i hz,mul_zero]

theorem band_ae {ν : Measure ℝ} {e h : ℝ}
    (z : ∀ s : Set ℝ, MeasurableSet s → (ν s = 0 ↔ volume (s ∩ Ioc e (e+h)) = 0)) :
    ∀ᵐ x ∂ν, x ∈ Ioc e (e+h) := by
  rw [ae_iff]
  change ν (Ioc e (e+h))ᶜ = 0
  rw [z _ measurableSet_Ioc.compl,compl_inter_self,measure_empty]

#print axioms GoT.SlowEdge.support
#print axioms GoT.SlowEdge.band_ae
end GoT.SlowEdge
