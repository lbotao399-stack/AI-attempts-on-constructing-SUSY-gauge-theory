import LatticeInvariant
import TwoPointBound

/-! # Two-field contact ambiguity on the common physical subsequence -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 20000
namespace Paper.Occupied.TwoPoint
open Filter
open scoped Topology SchwartzMap
noncomputable section

/-- Every extension of the same separated lattice data with the same
order differs by a finite sum of contact derivatives. Translation
invariance of the other extension gives invariant coefficients. -/
theorem lattice_contact_terms (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : ℕ → SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ)
    (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    (hn : Tendsto (fun n => ((N n).val : ℝ) * a n) atTop atTop)
    (m b : (k : ℕ) → (Fin k → Field) → ℕ)
    (hp : ∀ k (l : Fin k → Field), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ∀ f : 𝓢(Fin k → Space,ℂ),
        (∀ x ∈ tsupport f, ‖x‖ ≤ 2*t ∧ ∀ i j, i ≠ j → 1 ≤ t * ‖x i - x j‖) →
        ∀ᶠ n in atTop, ‖latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l f‖ ≤
          C * t^(b k l) * jetSize 0 (m k l) f) :
    ∃ (ψ : ℕ → ℕ) (T : (k : ℕ) → (Fin k → Field) → 𝓢(Fin k → Space,ℂ) →L[ℂ] ℂ),
      StrictMono ψ ∧ (∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)),
        HasCompactSupport f → (∀ x ∈ tsupport f, Function.Injective x) →
        Tendsto (fun j => latticeCorrelation (N:=N (ψ j)) (a (ψ j)) (β (ψ j))
          (w (ψ j)) (Z (ψ j)) l f) atTop (𝓝 (T k l f))) ∧
      (∀ k (l : Fin k → Field), ∃ M : ℝ, 0 ≤ M ∧ ∀ f,
        ‖T k l f‖ ≤ M * jetSize (m k l + (b k l + 1) + 8) (m k l + (b k l + 1)) f) ∧
      (∀ k (l : Fin k → Field) (v : Space) f,
        T k l (orbitTranslate (fun _ => v) f) = T k l f) ∧
      ∀ (l : Fin 2 → Field) (U : 𝓢(Sites,ℂ) →L[ℂ] ℂ),
        let r := m 2 l + (b 2 l + 1)
        (∃ D : ℝ, 0 ≤ D ∧ ∀ f, ‖U f‖ ≤ D * jetSize (r+8) r f) →
        (∀ f : 𝓢(Sites,ℂ), HasCompactSupport f → (∀ x ∈ tsupport f, Function.Injective x) →
          Tendsto (fun j => latticeCorrelation (N:=N (ψ j)) (a (ψ j)) (β (ψ j))
            (w (ψ j)) (Z (ψ j)) l f) atTop (𝓝 (U f))) →
        (∀ f, T 2 l f - U f = ∑ j ∈ Finset.range (r+1), ∑ p : Fin j → Fin 4,
          coefficient (T 2 l) U j p (normalJet j p f)) ∧
        (∀ j p, ∃ M : ℝ, 0 ≤ M ∧ ∀ g, ‖coefficient (T 2 l) U j p g‖ ≤ M * jetSize (r+8) r g) ∧
        ((∀ (v : Space) f, U (orbitTranslate (fun _ => v) f) = U f) →
          ∀ j p v g, coefficient (T 2 l) U j p (orbitTranslate v g) =
            coefficient (T 2 l) U j p g) := by
  obtain ⟨ψ,T,hψ,ht,hb,hi⟩ := lattice_tempered_invariant N a β w Z ha hz hn m b hp
  refine ⟨ψ,T,hψ,ht,hb,hi,?_⟩
  intro l U r hU hu
  obtain ⟨D,hD,hU⟩ := hU
  obtain ⟨C,hC,hT⟩ := hb 2 l
  exact ⟨contact_terms _ _ hC hD hT hU (fun f hf hs =>
    tendsto_nhds_unique (ht 2 l f hf hs) (hu f hf hs)),
    coefficient_bound _ _ hC hD hT hU,coefficient_invariant _ _ (hi 2 l)⟩

end
end Paper.Occupied.TwoPoint
