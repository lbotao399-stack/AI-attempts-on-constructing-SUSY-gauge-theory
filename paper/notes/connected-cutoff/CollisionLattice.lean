import CollisionExtend
import WindowPeriods

/-! # Joint tempered extensions for separated lattice limits

The only analytic estimate is a power in the radius and inverse
separation of a compact window. Its onset in the period may depend on
each joint test. All mixed field columns use one subsequence of periods.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 16000
namespace Paper.Occupied
open Filter
open scoped Topology SchwartzMap
noncomputable section

def pairDifference (k : ℕ) (p : {p : Fin k × Fin k // p.1 ≠ p.2}) :
    (Fin k → Space) →L[ℝ] Space :=
  (ContinuousLinearMap.proj p.val.1 : (Fin k → Space) →L[ℝ] Space) -
  (ContinuousLinearMap.proj p.val.2 : (Fin k → Space) →L[ℝ] Space)

theorem pairDifference_reach (k : ℕ) (p : {p : Fin k × Fin k // p.1 ≠ p.2})
    (x : Fin k → Space) :
    ∃ y, pairDifference k p y = 0 ∧ ‖x-y‖ ≤ ‖pairDifference k p x‖ := by
  let y := Function.update x p.val.1 (x p.val.2)
  refine ⟨y,?_,(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_⟩
  · change y p.val.1 - y p.val.2 = 0
    simp [y,Function.update_of_ne p.property.symm]
  · change ‖x i - y i‖ ≤ ‖x p.val.1 - x p.val.2‖
    by_cases h : i = p.val.1
    · simp [y,h]
    · simp [y,Function.update_of_ne h]

theorem pairDifference_separated (k : ℕ) :
    separatedRegion (pairDifference k) = {x | Function.Injective x} := by
  ext x
  constructor
  · intro h i j he
    by_contra hn
    exact h ⟨(i,j),hn⟩ (sub_eq_zero.mpr he)
  · intro h p hp
    exact p.property (h (sub_eq_zero.mp hp))

theorem pairDifference_window (k : ℕ) (t : ℝ) :
    collisionWindow (pairDifference k) t =
      {x | ‖x‖ ≤ 2*t ∧ ∀ i j, i ≠ j → 1 ≤ t * ‖x i - x j‖} := by
  ext x
  exact ⟨fun h => ⟨h.1,fun i j hij => h.2 ⟨(i,j),hij⟩⟩,
    fun h => ⟨h.1,fun p => h.2 _ _ p.property⟩⟩

private theorem pairDifference_open (k : ℕ) :
    IsOpen (separatedRegion (pairDifference k)) := by
  simp only [separatedRegion,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun p => isOpen_ne_fun
    (pairDifference k p).continuous continuous_const

/-- The actual lattice readings fix a common family of tempered
extensions from the two successive limits. No continuity assumption
is made on the intermediate functionals W. -/
theorem lattice_tempered_subsequence
    (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ) (w : ℕ → ℕ → SU2 → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ)
    (W : ℕ → (k : ℕ) → (Fin k → Field) → ((Fin k → Space) → ℂ) → ℂ)
    (hcut : ∀ k (l : Fin k → Field) (K : Set (Fin k → Space)),
      IsCompact K → (∀ x ∈ K, Function.Injective x) →
      ∀ᶠ p in atTop, ∀ f : 𝓢(Fin k → Space,ℂ), tsupport f ⊆ K →
      Tendsto (fun n => latticeCorrelation (N:=N p n) (a p n) (β p n) (w p n) (Z p n) l f)
        atTop (𝓝 (W p k l f)))
    (m b : (k : ℕ) → (Fin k → Field) → ℕ)
    (hp : ∀ k (l : Fin k → Field), ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      ∀ f : 𝓢(Fin k → Space,ℂ),
        (∀ x ∈ tsupport f, ‖x‖ ≤ 2*t ∧ ∀ i j, i ≠ j → 1 ≤ t * ‖x i - x j‖) →
        ∀ᶠ p in atTop, ‖W p k l f‖ ≤ C * t^(b k l) * jetSize 0 (m k l) f) :
    ∃ (ψ : ℕ → ℕ) (T : (k : ℕ) → (Fin k → Field) → 𝓢(Fin k → Space,ℂ) →L[ℂ] ℂ),
      StrictMono ψ ∧ (∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)),
        HasCompactSupport f → (∀ x ∈ tsupport f, Function.Injective x) →
        Tendsto (fun j => W (ψ j) k l f) atTop (𝓝 (T k l f))) ∧
      ∀ k (l : Fin k → Field), ∃ M : ℝ, 0 ≤ M ∧ ∀ f,
        ‖T k l f‖ ≤ M * jetSize (m k l + (b k l + 1)) (m k l + (b k l + 1)) f := by
  let V (k : ℕ) := separatedRegion (pairDifference k)
  have hc (k : ℕ) (l : Fin k → Field) (K : Set (Fin k → Space))
      (hK : IsCompact K) (hV : K ⊆ V k) := hcut k l K hK (by
    rw [show V k = _ from pairDifference_separated k] at hV
    exact fun _ hx => hV hx)
  choose C hC h using hp
  have hpow (k : ℕ) (l : Fin k → Field) (t : ℝ) (ht : 1 ≤ t) (f : 𝓢(Fin k → Space,ℂ))
      (hs : tsupport f ⊆ collisionWindow (pairDifference k) t) :
      ∀ᶠ p in atTop, ‖W p k l f‖ ≤ C k l * t^(b k l) * jetSize 0 (m k l) f := by
    rw [pairDifference_window] at hs
    exact h k l t ht f (fun _ hx => hs hx)
  have hb (k : ℕ) (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ))
      (hf : HasCompactSupport f) (hs : tsupport f ⊆ V k) :
      ∃ D : ℝ, ∀ᶠ p in atTop, ‖W p k l f‖ ≤ D := by
    obtain ⟨n,hn⟩ := Excision.restrict_eq (pairDifference k) hf hs
    refine ⟨_,hpow k l (2^n) (one_le_pow₀ one_le_two) f ?_⟩
    exact hn ▸ Excision.restrict_support (pairDifference k) _ _ f
  obtain ⟨ψ,S,hψ,hw,hS⟩ := lattice_period_subsequence N a β w Z V pairDifference_open W hc hb
  have hs (k : ℕ) (l : Fin k → Field) (t : ℝ) (ht : 1 ≤ t) (f : 𝓢(Fin k → Space,ℂ))
      (hf : tsupport f ⊆ collisionWindow (pairDifference k) t) :
      ‖S k l f‖ ≤ C k l * t^(b k l) * jetSize 0 (m k l) f := by
    have hcf := (collisionWindow_compact _ _).of_isClosed_subset (isClosed_tsupport _) hf
    have hsf := hf.trans (collisionWindow_subset _ _)
    exact le_of_tendsto (hw k l f hcf hsf).norm
      (hψ.tendsto_atTop.eventually (hpow k l t ht f hf))
  choose T M hM he hbound using fun k l =>
    collision_extend (pairDifference k) (S k l) (pairDifference_reach k)
      (fun K hK hV => (hS k l K hK hV).1) (hC k l) (hs k l)
  refine ⟨ψ,T,hψ,?_,fun k l => ⟨M k l,hM k l,hbound k l⟩⟩
  intro k l f hf ht
  have hv : tsupport f ⊆ separatedRegion (pairDifference k) := by
    rw [pairDifference_separated]
    exact fun _ hx => ht _ hx
  rw [he k l f hf hv]
  exact hw k l f hf hv

/-- For a single given trajectory of lattice parameters the power
bound on individual tests suffices. Neither a previously chosen limit
nor an estimate on any test meeting the diagonals enters. -/
theorem lattice_tempered_direct
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : ℕ → SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ)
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
      ∀ k (l : Fin k → Field), ∃ M : ℝ, 0 ≤ M ∧ ∀ f,
        ‖T k l f‖ ≤ M * jetSize (m k l + (b k l + 1)) (m k l + (b k l + 1)) f := by
  -- The outer index is the given sequence. The inner limit of the
  -- general compactness argument is constant in this specialization.
  exact lattice_tempered_subsequence (fun n _ => N n) (fun n _ => a n) (fun n _ => β n)
    (fun n _ => w n) (fun n _ => Z n)
    (fun n _ l => latticeCorrelation (N:=N n) (a n) (β n) (w n) (Z n) l)
    (fun _ _ _ _ _ => Eventually.of_forall fun _ _ _ => tendsto_const_nhds) m b hp


/-- The difference of any two extensions of the stated order
depends only on the jets along the pair collision planes. -/
theorem lattice_collision_unique {k m w : ℕ}
    (T U : 𝓢(Fin k → Space,ℂ) →L[ℂ] ℂ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hT : ∀ f, ‖T f‖ ≤ C * jetSize w m f) (hU : ∀ f, ‖U f‖ ≤ D * jetSize w m f)
    (he : ∀ f : 𝓢(Fin k → Space,ℂ), HasCompactSupport f →
      (∀ x ∈ tsupport f, Function.Injective x) → T f = U f)
    (f : 𝓢(Fin k → Space,ℂ))
    (hz : ∀ x, ¬ Function.Injective x → ∀ j ≤ m, iteratedFDeriv ℝ j f x = 0) :
    T f = U f := by
  refine collision_unique (pairDifference k) (pairDifference_reach k) T U hC hD hT hU ?_ f ?_
  · intro g hg hs
    rw [pairDifference_separated] at hs
    exact he g hg (fun _ hx => hs hx)
  · rw [pairDifference_separated]
    exact hz

end
end Paper.Occupied
