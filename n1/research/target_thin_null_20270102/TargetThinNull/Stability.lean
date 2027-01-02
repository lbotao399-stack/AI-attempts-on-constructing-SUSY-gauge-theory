import TargetThinNull.Moving

/-! Finite dimensional cancellation remains valid when the witnesses move and the allowed error depends on the last reading. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {l : ℕ}

def error (x : ((Fin l → ℂ) × ℂ) × (Fin l → ℂ)) : ℝ :=
  ‖∑ j, x.2 j * x.1.1 j‖ / (1 + ‖x.1.2‖)

theorem stability {ι : Type*} {u : Filter ι} {F : ι → Fin l → ℂ} {G : ι → ℂ}
    {f b : Fin l → ℂ} {g : ℂ}
    (t : ∀ j, Tendsto (fun i => F i j) u (𝓝 (f j))) (s : Tendsto G u (𝓝 g))
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in u, ∃ a : Fin l → ℂ,
      ‖a - b‖ ≤ ε ∧ ‖∑ j, a j * F i j‖ ≤ ε * (1 + ‖G i‖)) :
    ∑ j, b j * f j = 0 := by
  have c : ContinuousAt error ((f,g),b) := by
    unfold error
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by dsimp; positivity)
  have a : error ((f,g),b) ≤ 0 := by
    apply moving c ((tendsto_pi_nhds.mpr t).prodMk_nhds s)
    intro ε hε
    apply (h ε hε).mono
    rintro i ⟨a,ha,e⟩
    exact ⟨a,by rwa [dist_eq_norm],(div_le_iff₀ (by dsimp; positivity)).mpr e⟩
  have z : ‖∑ j, b j * f j‖ ≤ 0 := by
    simpa using (div_le_iff₀ (show (0:ℝ) < 1 + ‖g‖ by positivity)).mp a
  exact norm_le_zero_iff.mp z

end
end TargetThinNull

#print axioms TargetThinNull.error
#print axioms TargetThinNull.stability
