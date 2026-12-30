import MassLift.Resolve

/-! A determined physical direction in a finite-dimensional chart. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Module
variable {ι J D : Type*} {l : Filter ι} {d : ℕ}
variable [AddCommGroup D] [Module ℂ D]

theorem eventually_bounded {x : ι → ℂ} {a : ℂ}
    (h : Tendsto x l (𝓝 a)) : ∃ M : ℝ, ∀ᶠ i in l, ‖x i‖ ≤ M :=
  ⟨‖a‖ + 1, (h.norm.eventually (eventually_lt_nhds
    (by linarith : ‖a‖ < ‖a‖ + 1))).mono fun _ hi => hi.le⟩

theorem recover [FiniteDimensional ℂ D] [l.NeBot]
    (e : Basis (Fin d) ℂ D) (A : ι → J → D →ₗ[ℂ] ℂ) (L : J → D →ₗ[ℂ] ℂ)
    (h : ∀ j V, Tendsto (fun i => A i j V) l (𝓝 (L j V)))
    (sep : ∀ V, (∀ j, L j V = 0) → V = 0)
    {b : ι → J → ℂ} {u : J → ℂ} (hb : ∀ j, Tendsto (fun i => b i j) l (𝓝 (u j)))
    (T : ι → D →ₗ[ℂ] D) (w : ι → D)
    (ker : ∀ i V, T i V = 0 → ∀ j, A i j V = 0)
    (equal : ∀ i V, T i V = w i → ∀ j, A i j V = b i j) :
    ∃ (x : ι → Fin d → ℂ) (y : Fin d → ℂ), Tendsto x l (𝓝 y) ∧
      (∀ j, L j (e.equivFun.symm y) = u j) ∧
      (∀ᶠ i in l, Function.Bijective (T i) ∧ T i (e.equivFun.symm (x i)) = w i) := by
  obtain ⟨x, B, -, hB⟩ := match_by_probes e A L h sep
    (b := b) (fun j => eventually_bounded (hb j)) T w ker equal
  obtain ⟨y, hy, test⟩ := identify e A L h sep (x := x)
    (B := B) (hB.mono fun _ h' => h'.2.2) (b := u) (fun j =>
      (hb j).congr' (hB.mono fun i h' => (equal i _ h'.2.1 j).symm))
  exact ⟨x, y, hy, test, hB.mono fun _ h' => ⟨h'.1, h'.2.1⟩⟩

#print axioms MassLift.eventually_bounded
#print axioms MassLift.recover

end MassLift
end
