import TargetBareTransport.BareLimits

/-! Transfer the full separated-word price with its original power of the support distance. The finite-set image argument is due to the independent Dot calculation ManyFromBareNull. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}

def many {V : Type} (p : ℕ → ℝ) (T : ℕ → Word V → ℂ) : Prop :=
  ∀ A : Finset V, ∃ (C : ℝ) (K j : ℕ), ∀ᶠ m in atTop, ∀ (ε : ℝ) (w : Word V),
    0 < ε → ε ≤ 1 → (∀ e ∈ w, e.1 ∈ A) → Apart (p m) ε w →
    (∀ e ∈ w, ∀ x ∈ tsupport e.2, ∀ μ, |x μ| ≤ p m / 2) →
      ‖T m w‖ ≤ Real.exp (C * p m ^ 4) *
        (w.map fun e => C / ε ^ K * (Finset.range (j+1)).sup (SchwartzMap.seminorm ℂ 0) e.2).prod

theorem many_map {V W : Type} (f : V → W) {T : ℕ → Word V → ℂ} {L : ℕ → Word W → ℂ}
    (e : ∀ m w, Separate (p m) w → T m w = L m (words f w)) (a : many p L) :
    many p T := by
  classical
  intro A
  obtain ⟨C,K,j,b⟩ := a (A.image f)
  refine ⟨C,K,j,?_⟩
  filter_upwards [b] with m hm
  intro ε w hε h₁ hA hw box
  have mem : ∀ x ∈ words f w, x.1 ∈ A.image f := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_image.mpr ⟨y.1,hA y hy,rfl⟩
  rw [e m w ⟨ε,hε,hw⟩]
  have s := hm ε _ hε h₁ mem ((apart f).mpr hw) (by
    simpa only [words,List.forall_mem_map] using box)
  simpa only [words,List.map_map,Function.comp_def] using s

theorem many_iff (h : IsBare X mix ι) (hc : IsCutoff c) (s : marked p N c β Z mix ref)
    (mono : StrictMono φ) {T : ℕ → Word X.R → ℂ} (l : X.CutoffLimit c β φ T) :
    many p T ↔ many p (restrict ι T) := by
  obtain ⟨f,e⟩ := section_exists h
  exact ⟨many_map ι (fun _ _ _ => rfl),many_map _ (recover_eq h hc s f e mono l)⟩

theorem bare_many_iff (h : IsBare X mix ι) (hc : IsCutoff c) (s : marked p N c β Z mix ref) :
    (∀ φ T, StrictMono φ → X.CutoffLimit c β φ T → many p T) ↔
    (∀ φ T, StrictMono φ → bareLimit p N c β mix φ T → many p T) := by
  constructor
  · intro a φ T mono l
    obtain ⟨f,e⟩ := section_exists h
    have lim := recover_limit h hc s f e mono l
    apply many_map ι _ (a φ _ mono lim)
    intro m w hw
    exact tendsto_nhds_unique (l m w hw) (restrict_limit h lim m w hw)
  · intro a φ T mono l
    exact (many_iff h hc s mono l).mpr (a φ _ mono (restrict_limit h l))

end
end TargetBareTransport

#print axioms TargetBareTransport.many
#print axioms TargetBareTransport.many_map
#print axioms TargetBareTransport.many_iff
#print axioms TargetBareTransport.bare_many_iff
