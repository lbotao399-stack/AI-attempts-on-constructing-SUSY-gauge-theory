import LoScalarNorm

/-!
# Extend a short real word orbit by constants on either side
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzRaw
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {w : W} {δ : ℝ}

theorem local_chart (m : Motions P) (f : Functional P K) (p : 0 < δ)
    (r : ∀ s : ℝ, |s| < δ → Positive P (P.turn s w)) :
    ∃ G : ℝ → T.H, G 0 = P.val w ∧ Continuous G ∧
      ∀ t : ℝ, |t| < δ/2 → Positive P (P.turn t w) ∧ G t = P.val (P.turn t w) := by
  let b := δ/2
  let k := fun t => max (-b) (min b t)
  have q : 0 < b := half_pos p
  have c : Continuous k := by unfold k;fun_prop
  have e (t : ℝ) (ht : |t| < b) : k t = t := by
    rw [abs_lt] at ht
    exact (congrArg (max (-b)) (min_eq_right ht.2.le)).trans (max_eq_right ht.1.le)
  refine ⟨fun t => P.val (P.turn (k t) w),?_,?_,?_⟩
  · simp only [e 0 (by simpa using q),m.turn_zero]
  · apply continuous_iff_continuousAt.mpr
    intro t
    have j : |k t| < δ := by
      have a : -b ≤ k t := le_max_left _ _
      have z : k t ≤ b := max_le (by linarith) (min_le_left _ _)
      rw [abs_lt]
      dsimp [b] at a z
      constructor <;> linarith
    have u : ∀ᶠ s : ℝ in 𝓝 (k t), Positive P (P.turn s w) := by
      filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const j] with s h
      exact r s h
    exact (scalar_local m f u).comp c.continuousAt
  · intro t ht
    exact ⟨r _ (by linarith),by simp only [e t ht]⟩

#print axioms LorentzRaw.local_chart
end LorentzRaw
