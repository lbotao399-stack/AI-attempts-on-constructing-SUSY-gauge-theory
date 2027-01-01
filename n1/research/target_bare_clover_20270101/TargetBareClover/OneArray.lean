import TargetBareClover.Frame

/-! The six remaining analytical tests, on one presentation of one array. Neither rotation covariance nor membership in the bare algebra is an input. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open TargetBareTransport

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Wave}
  {μ : ℕ → ℕ → Mixing} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}

def tests (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (e : ℕ → ℝ) (Z : ℕ → ℕ → Wave) (μ : ℕ → ℕ → Mixing)
    (m : Mixing) (X : RawArray p N Z) : Prop :=
  ProductBounds c p N β Z ∧ bareBound p N c β μ ∧
  probes p N c β Z μ (calibrated m) ∧ (∀ k, Nonempty (X.WordComparison c β k)) ∧
  (∀ φ T, StrictMono φ → bareLimit p N c β μ φ T → many p T) ∧ energy X c β e

theorem physical {X : RawArray p N (waves Z)} {ι : Bare →ₗ[ℂ] X.R}
    (h : IsBare X (mixtures μ) ι) (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (m : Mixing) :
    (∃ a : OneArray c p N β e, a.Products ∧ a.Z = waves Z ∧ a.mix = mixtures μ ∧
      a.ref = calibrated m) ↔ tests p N c β e (waves Z) (mixtures μ) m X := by
  rw [fixed h hc hp,tests,probes_iff h hc,calibrate_erase]
  exact ⟨fun r => r.2.2.2.2, fun r => ⟨fun _ _ => wave_block _,fun _ _ => wave_swap _,
    fun _ _ => orbit_allowed _,calibrate_turn m,r⟩⟩

theorem realized (a : OneArray c p N β e) :
    waves a.Z = a.Z ∧ mixtures a.mix = a.mix := by
  constructor
  · exact funext fun k => funext fun n => wave_fixed _ (a.blocks k n) (a.antisymmetric k n)
  · exact funext fun k => funext fun n => orbit_fixed (a.turns k n)

theorem physical_iff (hc : IsCutoff c) (hp : ∀ i, 0 < p i) :
    (∃ a : OneArray c p N β e, a.Products ∧ a.Z = waves Z ∧ a.mix = mixtures μ) ↔
    ∃ (m : Mixing) (X : RawArray p N (waves Z)) (ι : Bare →ₗ[ℂ] X.R),
      IsBare X (mixtures μ) ι ∧ tests p N c β e (waves Z) (mixtures μ) m X := by
  obtain ⟨X,ι,h⟩ := raw p N Z μ
  constructor
  · intro ha
    obtain ⟨_,_,_,⟨f,hf,t⟩,r,s,d,v,w⟩ := (choose_reference h hc hp).mp ha
    refine ⟨extend (f.comp faces),X,ι,h,r,s,?_,d,v,w⟩
    rw [probes_iff h hc,calibrate_erase,calibrate_all f hf]
    exact (probes_iff h hc).mp t
  · rintro ⟨m,Y,κ,hk,t⟩
    obtain ⟨a,g,r,s,_⟩ := (physical hk hc hp m).mpr t
    exact ⟨a,g,r,s⟩

def fitted (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (e : ℕ → ℝ) : Prop :=
  ∃ (Z : ℕ → ℕ → Wave) (μ : ℕ → ℕ → Mixing) (m : Mixing)
    (X : RawArray p N (waves Z)) (ι : Bare →ₗ[ℂ] X.R),
    IsBare X (mixtures μ) ι ∧ tests p N c β e (waves Z) (mixtures μ) m X

theorem array_iff (hc : IsCutoff c) (hp : ∀ i, 0 < p i) :
    (∃ a : OneArray c p N β e, a.Products) ↔ fitted p N c β e := by
  constructor
  · rintro ⟨a,g⟩
    exact ⟨a.Z,a.mix,(physical_iff hc hp).mp
      ⟨a,g,(realized a).1.symm,(realized a).2.symm⟩⟩
  · rintro ⟨Z,μ,t⟩
    obtain ⟨a,g,_⟩ := (physical_iff hc hp).mpr t
    exact ⟨a,g⟩

end
end TargetBareClover

#print axioms TargetBareClover.tests
#print axioms TargetBareClover.physical
#print axioms TargetBareClover.realized
#print axioms TargetBareClover.physical_iff
#print axioms TargetBareClover.fitted
#print axioms TargetBareClover.array_iff
