import TargetProductReadings.SimpleData

/-! A compact test of mass one realizes the singleton coefficient with its literal time factor. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

theorem one_test :
    ∃ b : TestSpace Space, HasCompactSupport b ∧ (∫ x : Space, b x) = 1 := by
  let χ : ContDiffBump (0 : Space) := ⟨1,2,by norm_num,by norm_num⟩
  let f : Space → ℂ := fun x => χ.normed volume x
  have hf : HasCompactSupport f :=
    (χ.hasCompactSupport_normed (μ := volume)).comp_left (g := Complex.ofReal)
      Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp χ.contDiff_normed
  refine ⟨hf.toSchwartzMap hs,hf,?_⟩
  change (∫ x : Space, (χ.normed volume x : ℂ)) = 1
  rw [integral_complex_ofReal,χ.integral_normed,Complex.ofReal_one]

theorem singleton_box {b : TestSpace Space} (h : HasCompactSupport b) :
    Cuts (fun _ : Fin 1 => b) := by
  refine ⟨fun _ => tsupport b,⟨fun _ => h,?_⟩,fun _ => Subset.rfl⟩
  exact fun _ _ i j hij => False.elim (hij.ne (Subsingleton.elim i j))

theorem singleton_mass {b : TestSpace Space} (h : (∫ x : Space, b x) = 1) :
    (∫ y : Sites 1, Boundary.tensor (fun _ : Fin 1 => b) y) = 1 := by
  have he : (∫ y : Fin 1 → Space, b (y 0)) = ∫ x, b x :=
    (volume_preserving_funUnique (Fin 1) Space).integral_comp' (g := b)
  simpa [Boundary.tensor_apply,Fin.prod_univ_succ] using he.trans h

end
end TargetReconstruction.UniformOrder
