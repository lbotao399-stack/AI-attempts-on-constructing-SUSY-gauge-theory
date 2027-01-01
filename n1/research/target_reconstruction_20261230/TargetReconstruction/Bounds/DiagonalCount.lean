import TargetReconstruction.Bounds.DiagonalBaire
import TargetReconstruction.Identities.Separable

/-! A common subsequence for countably many words. -/

namespace TargetReconstruction.Bounds.Diagonal
open Paper Filter CutoffProof TopologicalSpace
open scoped Topology Uniformity SchwartzMap
noncomputable section

/-- Take one subsequence in a countable product of closed balls. -/
private lemma extract {A : Type} [Countable A] (u : ℕ → A → ℂ)
    (hb : ∀ a, ∃ B : ℝ, ∀ᶠ n in atTop, ‖u n a‖ ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ a, Converges fun n => u (φ n) a := by
  have hall (a : A) : ∃ B : ℝ, ∀ n, ‖u n a‖ ≤ B := by
    have h : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖u n a‖) := hb a
    obtain ⟨B, hB⟩ := h.bddAbove_range
    exact ⟨B, fun n => hB (Set.mem_range_self n)⟩
  choose B hB using hall
  have hprod : IsCompact (Set.univ.pi fun a => Metric.closedBall (0 : ℂ) (B a)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨x, -, φ, hφ, ht⟩ := hprod.tendsto_subseq (x := u)
    (fun n a _ => mem_closedBall_zero_iff.mpr (hB a n))
  exact ⟨φ, hφ, fun a => ⟨x a, tendsto_pi_nhds.mp ht a⟩⟩

/-- A dense sequence in each space of supported tests. -/
lemma dense_tests (L : Set Space) : ∃ d : ℕ → supported L, DenseRange d := by
  letI := SectorIdentity.test_separable
  letI : (𝓤 Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  letI : SecondCountableTopology Test := inferInstance
  letI : SecondCountableTopology (supported L) :=
    inferInstanceAs (SecondCountableTopology ↥(supported L : Set Test))
  exact exists_dense_seq _

variable {ι R : Type} [Countable ι]

/-- Each index records a system, a length, a support tuple and two tuples of integers. -/
lemma extract_words (T : ι → ℕ → Word R → ℂ)
    (G : ι → ∀ k, (Fin k → Set Space) → Prop) (b : ℕ → R)
    (d : ∀ L : Set Space, ℕ → supported L)
    (hc : ∀ i, Countably (G i))
    (hk : ∀ i k K, G i k K → ∀ j, IsCompact (K j))
    (hb : ∀ i k K, G i k K → PointBound (T i) K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i k K, G i k K →
      ∃ L, G i k L ∧ (∀ j, K j ⊆ L j) ∧
        ∀ a r : Fin k → ℕ, Converges fun n =>
          T i (φ n) (word (b ∘ a) (fun j => (d (L j) (r j)).val)) := by
  choose C hC hG hcover using fun i k => hc i k
  letI : ∀ i k, Countable ↥(C i k) := fun i k => (hC i k).to_subtype
  let A := Σ i : ι, Σ k : ℕ, ↥(C i k) × (Fin k → ℕ) × (Fin k → ℕ)
  let u (n : ℕ) (q : A) : ℂ :=
    T q.1 n (word (b ∘ q.2.2.2.1) (fun j => (d (q.2.2.1.val j) (q.2.2.2.2 j)).val))
  have hu (q : A) : ∃ B : ℝ, ∀ᶠ n in atTop, ‖u n q‖ ≤ B := by
    rcases q with ⟨i, k, L, a, r⟩
    have hL := hG i k L.val L.property
    exact hb i k L.val hL (b ∘ a) (fun j => (d (L.val j) (r j)).val)
      (fun j => (mem_supported (hk i k _ hL j).isClosed _).mp (d _ _).property)
  obtain ⟨φ, hφ, h⟩ := extract u hu
  refine ⟨φ, hφ, ?_⟩
  intro i k K hK
  obtain ⟨L, hL, hsub⟩ := hcover i k K hK
  exact ⟨L, hG i k L hL, hsub, fun a r => h ⟨i, k, ⟨L, hL⟩, a, r⟩⟩

end
end TargetReconstruction.Bounds.Diagonal
