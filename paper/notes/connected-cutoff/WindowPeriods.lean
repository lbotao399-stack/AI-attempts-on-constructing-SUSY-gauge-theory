import WindowLattice

/-! # A common subsequence of periods after taking the cutoff limits

Only the limiting readings at each period need a bound uniform in
the period. No bound uniform in both the cutoff and the period is used.
All sufficiently large periods must contain each given compact window. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 16000
namespace Paper.Occupied
open Filter
open scoped Topology SchwartzMap
noncomputable section

section Limit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform finite order on the tail, with the same order and constant
for the limit. The start of this tail is independent of the test. -/
theorem window_limit_order (L : ℕ → (E → ℂ) → ℂ)
    {K : Set E} (hK : IsCompact K)
    (hL : ∀ᶠ n in atTop, WindowRegular K (L n))
    (hb : ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K → ∃ C : ℝ, ∀ᶠ n in atTop, ‖L n f‖ ≤ C)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (V : (E → ℂ) → ℂ)
    (hv : ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K → Tendsto (fun n => L (φ n) f) atTop (𝓝 (V f))) :
    WindowRegular K V ∧
    ∃ (m b : ℕ) (C : ℝ), 0 < C ∧
      ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K → ∀ D : ℝ, 0 ≤ D →
      (∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
      (∀ n ≥ b, ‖L n f‖ ≤ C * D) ∧ ‖V f‖ ≤ C * D := by
  obtain ⟨b,h⟩ := eventually_atTop.mp hL
  let F (n : ℕ) := L (max n b)
  have hF (n : ℕ) : WindowRegular K (F n) := h _ (le_max_right _ _)
  have he (f : 𝓢(E,ℂ)) (hf : tsupport f ⊆ K) :
      Tendsto (fun n => F (φ n) f) atTop (𝓝 (V f)) := by
    refine (hv f hf).congr' ?_
    filter_upwards [hφ.eventually (eventually_ge_atTop b)] with n hn
    simp only [F,max_eq_left hn]
  refine ⟨windowRegular_limit _ hK (fun n => hF (φ n)) V he,?_⟩
  obtain ⟨m,C,hC,hm⟩ := window_finite_order F hK hF (fun f hf => by
    obtain ⟨D,hD⟩ := window_bound_of_eventual (hb f hf)
    exact ⟨D,fun n => hD _⟩)
  refine ⟨m,b,C,hC,fun f hf D hD hd => ⟨?_,?_⟩⟩
  · intro n hn
    simpa only [F,max_eq_left hn] using hm f hf D hD hd n
  · exact le_of_tendsto (he f hf).norm (Eventually.of_forall fun n => hm f hf D hD hd (φ n))

end Limit

/-- The input W p is obtained from the actual lattice correlations at
period index p, on every compact region eventually contained in that
period. The order of limits is cutoff first, then period. The result
includes local finite order in the specified open region. -/
theorem lattice_period_subsequence
    (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ) (w : ℕ → ℕ → SU2 → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ)
    (U : (k : ℕ) → Set (Fin k → Space)) (hU : ∀ k, IsOpen (U k))
    (W : ℕ → (k : ℕ) → (Fin k → Field) → ((Fin k → Space) → ℂ) → ℂ)
    (hcut : ∀ k (l : Fin k → Field) (K : Set (Fin k → Space)), IsCompact K → K ⊆ U k →
      ∀ᶠ p in atTop, ∀ f : 𝓢(Fin k → Space,ℂ), tsupport f ⊆ K →
      Tendsto (fun n => latticeCorrelation (N:=N p n) (a p n) (β p n) (w p n) (Z p n) l f)
        atTop (𝓝 (W p k l f)))
    (hb : ∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)),
      HasCompactSupport f → tsupport f ⊆ U k →
      ∃ C : ℝ, ∀ᶠ p in atTop, ‖W p k l f‖ ≤ C) :
    ∃ (ψ : ℕ → ℕ) (S : (k : ℕ) → (Fin k → Field) → ((Fin k → Space) → ℂ) → ℂ),
      StrictMono ψ ∧
      (∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)),
        HasCompactSupport f → tsupport f ⊆ U k →
        Tendsto (fun j => W (ψ j) k l f) atTop (𝓝 (S k l f))) ∧
      ∀ k (l : Fin k → Field) (K : Set (Fin k → Space)), IsCompact K → K ⊆ U k →
        WindowRegular K (S k l) ∧
        ∃ (m b : ℕ) (C : ℝ), 0 < C ∧
          ∀ f : 𝓢(Fin k → Space,ℂ), tsupport f ⊆ K → ∀ D : ℝ, 0 ≤ D →
          (∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
          (∀ p ≥ b, ‖W p k l f‖ ≤ C * D) ∧ ‖S k l f‖ ≤ C * D := by
  classical
  have reg (k : ℕ) (l : Fin k → Field) (K : Set (Fin k → Space))
      (hK : IsCompact K) (hs : K ⊆ U k) :
      ∀ᶠ p in atTop, WindowRegular K (W p k l) := by
    filter_upwards [hcut k l K hK hs] with p hp
    exact lattice_limit_regular (N p) (a p) (β p) (w p) (Z p) l hK (W p k l) hp
  let I := Σ k : ℕ, Fin k → Field
  let E (i : I) := Fin i.1 → Space
  let L (i : I) (p : ℕ) := W p i.1 i.2
  obtain ⟨ψ,hψ,ht⟩ := window_open_subsequence E L (fun i => U i.1) (fun i => hU i.1)
    (fun i => reg i.1 i.2) (fun i => hb i.1 i.2)
  let S (k : ℕ) (l : Fin k → Field) (f : (Fin k → Space) → ℂ) :=
    limUnder atTop (fun j => W (ψ j) k l f)
  have hv (k : ℕ) (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ))
      (hf : HasCompactSupport f) (hs : tsupport f ⊆ U k) :
      Tendsto (fun j => W (ψ j) k l f) atTop (𝓝 (S k l f)) :=
    tendsto_nhds_limUnder (ht ⟨k,l⟩ f hf hs)
  refine ⟨ψ,S,hψ,hv,fun k l K hK hs => ?_⟩
  exact window_limit_order (fun p => W p k l) hK (reg k l K hK hs)
    (fun f hf => hb k l f (hK.of_isClosed_subset (isClosed_tsupport _) hf) (hf.trans hs))
    hψ.tendsto_atTop (S k l)
    (fun f hf => hv k l f (hK.of_isClosed_subset (isClosed_tsupport _) hf) (hf.trans hs))

end
end Paper.Occupied
