import XuGap.TransportCosts

/-! Move a signed slot number through all levels. Candidate sets can be nonmeasurable. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {Ω : Type*}


def chain (L : ℕ → Level Ω) (n : ℕ) (x : Ω) (q : ℤ) (J : ℕ) :=
  ∃ C : ℕ → Set ℤ,
    (good (L n) x → q ∈ C n) ∧
    (∀ j < n, good (L j) x → good (L (j+1)) x → C (j+1) ⊆ C j) ∧
    (good (L 0) x → ∀ z ∈ C 0, z.natAbs ≤ J)

def segment (J : ℕ) : Finset ℤ := Finset.Icc (-(J:ℤ)) J

theorem transport_down {C : ℕ → Set ℤ} {q : ℤ} {n : ℕ}
    (h : q ∈ C n) (hs : ∀ j < n, C (j+1) ⊆ C j) : q ∈ C 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ih (hs n (Nat.lt_succ_self n) h)
      (fun j hj => hs j (Nat.lt_succ_of_lt hj))

theorem segment_iff {q : ℤ} {J : ℕ} : q ∈ segment J ↔ q.natAbs ≤ J := by
  rw [segment, Finset.mem_Icc, ← abs_le, Int.abs_eq_natAbs, Int.ofNat_le]

theorem segment_size (J : ℕ) : (segment J).card = 2*J+1 := by
  rw [segment, Int.card_Icc]
  omega

theorem local_to_segment {L : ℕ → Level Ω} {n J : ℕ} {x : Ω} {q : ℤ}
    (hc : chain L n x q J) (h : success L (n+1) x) : q ∈ segment J := by
  obtain ⟨C, hi, hs, he⟩ := hc
  have hg : ∀ j ≤ n, good (L j) x := fun j hj =>
    h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  apply segment_iff.mpr
  exact he (hg _ (Nat.zero_le _)) _ (transport_down (hi (hg n le_rfl))
    (fun i h' => hs i h' (hg i h'.le) (hg (i+1) h')))

theorem chain_of_steps {L : ℕ → Level Ω} {n J : ℕ} {x : Ω} {q : ℤ}
    (f : ℕ → ℤ) (hi : good (L n) x → q = f n)
    (hs : ∀ i < n, good (L i) x → good (L (i+1)) x → f (i+1) = f i)
    (he : good (L 0) x → (f 0).natAbs ≤ J) : chain L n x q J := by
  refine ⟨fun i => {f i}, ?_, ?_, ?_⟩
  · exact hi
  · intro i hi' hl hu
    exact Set.singleton_subset_iff.mpr (hs i hi' hl hu)
  · intro hg z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact he hg

#print axioms XuGap.LocalIndex.chain
#print axioms XuGap.LocalIndex.segment
#print axioms XuGap.LocalIndex.transport_down
#print axioms XuGap.LocalIndex.segment_iff
#print axioms XuGap.LocalIndex.segment_size
#print axioms XuGap.LocalIndex.local_to_segment
#print axioms XuGap.LocalIndex.chain_of_steps

end XuGap.LocalIndex
end
