import TargetShortDistance.Running

/-! A uniform interval limit, with no relation imposed on the lengths of intervals. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

structure Interval where
  first : ℕ
  last : ℕ
  ordered : first ≤ last

/-- Uniform over every endpoint above the starting level. -/
def late : Filter Interval := comap Interval.first atTop

theorem uniform {P : Interval → Prop} :
    (∀ᶠ u in late, P u) ↔ ∀ᶠ i in atTop, ∀ q, ∀ h : i ≤ q, P ⟨i,q,h⟩ := by
  rw [late,eventually_comap]
  constructor
  · exact fun t => t.mono fun _ b q h => b ⟨_,q,h⟩ rfl
  intro t
  filter_upwards [t] with i e
  rintro ⟨a,b,h⟩ ha
  change a = i at ha
  subst a
  exact e b h

theorem later {u : ℕ → ℕ} (h : StrictMono u) :
    Tendsto (fun i => (⟨i,u i,h.id_le i⟩ : Interval)) atTop late := by
  refine tendsto_def.mpr fun s hs => ?_
  exact (uniform.mp (show ∀ᶠ i in late, i ∈ s from hs)).mono fun i e => e (u i) _

theorem inverse_limit {X : Type} {l : Filter X} {F : X → Plane}
    (t : Tendsto F l (𝓝 1)) : Tendsto (fun i => (F i)⁻¹) l (𝓝 1) := by
  have h : ContinuousAt Ring.inverse (1 : Plane).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simp)
  have e : (1 : Plane)⁻¹ = 1 := by
    simpa only [mul_one] using Matrix.nonsing_inv_mul (1 : Plane) (by simp)
  simpa only [Function.comp_def,e] using
    (continuousAt_matrix_inv _ h).tendsto.comp t

end
end TargetReconstruction.ShortTest.Charged
