import TargetProductReadings.ScalarCenter
import TargetProductReadings.UnitProbe

/-! The one-point limits in the centered family force the two continuum constants to vanish. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}
variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

theorem one_pairing (E : Euclidean o G) (u : Bool) {b : TestSpace Space}
    (hb : (∫ x, b x) = 1) :
    target G j (fun _ : Fin 1 => Paper.Field.bilinear u) (Boundary.tensor (fun _ => b)) =
      G 1 0 (fun _ => j (TargetReconstruction.unit (.bilinear u))) := by
  unfold target
  have he (y : Sites 1) := one_constant E y (fun _ => j (TargetReconstruction.unit (.bilinear u)))
  simp only [timeFactor,Finset.prod_const_one,mul_one,he,integral_mul_const,
    singleton_mass hb,one_mul]

theorem necessary_center (hc : IsCutoff c) (hs : CenteredPath c R) (E : Euclidean o G)
    (p : EvenWords 1 G j c R) : CenteredPoints G j := by
  intro u
  obtain ⟨b,hb,he⟩ := one_test
  let l : Fin 1 → Paper.Field := fun _ => .bilinear u
  have hp := p 1 le_rfl l (by simp [l,wordSign,gradeSign]) _ (singleton_box hb)
  exact (one_pairing (j := j) E u he).symm.trans
    (tendsto_nhds_unique hp (singleton_limit hc hs l (fun _ => b)))

theorem centered_even (hc : IsCutoff c) (hs : CenteredPath c R) (E : Euclidean o G) :
    EvenWords 1 G j c R ↔ CenteredPoints G j ∧ EvenWords 2 G j c R := by
  refine ⟨fun h => ⟨necessary_center hc hs E h,fun _ hk => h _ (le_trans (by decide) hk)⟩,?_⟩
  rintro ⟨h₀,h⟩ k hk l hw b hb
  rcases hk.eq_or_lt with rfl|hk
  · rw [scalar_center E h₀ l hw b]
    exact singleton_limit hc hs _ _
  exact h k hk l hw b hb

end
end TargetReconstruction.UniformOrder
