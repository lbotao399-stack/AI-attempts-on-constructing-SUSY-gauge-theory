import TargetThinRank.Source

/-! The same effective planes work for every finite set of experiments. No limit of plane bases is assumed. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}
variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : I → Experiment X.R E}
variable {ν : ℕ} {U C : ℕ × ℕ → Fin ν → E} {P : ℕ × ℕ → Fin ν → E →L[ℂ] ℂ}
    {L : ℕ × ℕ → E ≃L[ℂ] E} {B : ℝ}

theorem finite_planes (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0))
    (src : onRows X c β φ ψ T L U B) :
    fits stages (measurements X c β φ ψ T) (fun k => plane (L k) (U k)) := by
  obtain ⟨V,hV⟩ := adapted L pos tri err
  apply fit_from_columns hc hp hN a zero_le_one (hV.mono fun _ h => h.2.1)
  intro i
  rw [stages,eventually_curry_iff] at hV
  filter_upwards [src i,hV] with u r z
  obtain ⟨A,K,d,a₀,d₀,g⟩ := r
  refine ⟨A,K,d,a₀,d₀,?_⟩
  filter_upwards [g,z] with v b m j
  exact on_lattice hc (b _ (m.2.2 j))

theorem field_lower (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : StrictMono φ)
    (hS : X.CutoffLimit c β φ S)
    (hW : PeriodLimit ψ S W₀) (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    (pos : 0 ≤ B) (tri : ∀ᶠ k in stages, triangular (C k) (P k) B)
    (err : ∀ i, Tendsto (fun k => C k i - U k i) stages (𝓝 0))
    (src : onRows X c β φ ψ T L U B) :
    ν ≤ Module.finrank ℂ (nullSpace W₀ T) := by
  apply (rank_iff hS hW grow T ν).mpr
  intro s δ t
  have h := (effective L pos tri err).and (finite_planes hc hp hN a pos tri err src s δ t)
  rw [stages,eventually_curry_iff] at h
  exact h.frequently.mono fun _ u => u.frequently.mono fun _ z => ⟨_,z.1.1.ge,z.2⟩

end
end TargetThinRank

#print axioms TargetThinRank.finite_planes
#print axioms TargetThinRank.field_lower
