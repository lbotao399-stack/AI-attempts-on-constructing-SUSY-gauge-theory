import TargetReconstruction.Periodic.ChainBounded

/-! # Counting the links in cells that meet the outer words -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Chain
variable {V : Type}

/-- At most `M` numbers have the same quotient by `M`. So few numbers have a quotient in a short list. -/
theorem count_div {M : ℕ} (hM : 0 < M) (Z : List ℤ) (k : ℕ) (t : ℕ → Bool) (ht : ∀ j, t j = true → ((j / M : ℕ) : ℤ) ∈ Z) :
    (List.range k).countP t ≤ Z.length * M := by
  classical
  have h1 : (List.range k).countP t = ((Finset.range k).filter fun j => t j = true).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext j; simp
  rw [h1]
  refine (Finset.card_le_card_of_forall_subsingleton (s := (Finset.range k).filter fun j => t j = true)
    (t := Z.toFinset ×ˢ Finset.range M) (fun j z => z = (((j / M : ℕ) : ℤ), j % M)) ?_ ?_).trans ?_
  · intro j hj
    exact ⟨_, Finset.mem_product.2 ⟨List.mem_toFinset.2 (ht j (Finset.mem_filter.1 hj).2), Finset.mem_range.2 (Nat.mod_lt _ hM)⟩, rfl⟩
  · rintro ⟨z, r⟩ - i ⟨-, hi⟩ j ⟨-, hj⟩
    have h := hi.symm.trans hj
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    rw [← Nat.div_add_mod i M, ← Nat.div_add_mod j M, h.1, h.2]
  · rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right _ (List.toFinset_card_le Z)

variable [AddCommGroup V] [Module ℂ V] {G : Points V}

/-- The larger kind is needed for at most the number of outer fields times M links. -/
theorem mixed_le {ℓ : ℝ} (hℓ : 0 < ℓ) (C : Constants V)
    (cells : ∀ κ c w, Decreasing w → InCells ℓ κ c w → ‖value G w‖ ≤ C.factors κ c w)
    {κ : Bool → Kind V} (ep : ∀ t, 0 < (κ t).ε ∧ (κ t).ε ≤ 1)
    (sub : (κ false).labels ⊆ (κ true).labels) (eps : (κ true).ε ≤ (κ false).ε)
    {a b : Word V} {O : ℕ → V × Test} {k M : ℕ} (hM : 0 < M) (ho : Decreasing (a ++ (List.range k).map O ++ b)) {N B : ℝ} (hN : 0 < N) 
    (a1 : ∀ p ∈ a ++ b, p.1 ∈ (κ true).labels) (a2 : ∀ p ∈ a ++ b, ∃ n, tsupport p.2 ⊆ Cell ℓ (κ true).ε n)
    (a3 : ∀ p ∈ a ++ b, size (C.r (κ true).labels) p.2 ≤ B)
    (b1 : ∀ i, (O i).1 ∈ (κ false).labels) (b2 : ∀ i, ∃ n, tsupport (O i).2 ⊆ Cell ℓ (κ false).ε n)
    (b3 : ∀ i, size (C.r (κ false).labels) (O i).2 ≤ N) (b4 : ∀ i, size (C.r (κ true).labels) (O i).2 ≤ B)
    (b5 : ∀ i : ℕ, -cellOf ℓ (tsupport (O i).2) 3 - 1 = ((i / M : ℕ) : ℤ))
    (s1 : (a ++ (List.range k).map O ++ b).Pairwise (Sep (κ true).ε)) (s2 : ((List.range k).map O).Pairwise (Sep (κ false).ε)) :
    ‖value G (a ++ (List.range k).map O ++ b)‖ ≤ (factor C (κ false) * N) ^ ((a ++ b).length + k) *
      max 1 (factor C (κ true) * B / (factor C (κ false) * N)) ^ ((a ++ b).length + (a ++ b).length * M) := by
  classical
  let c : V × Test → Fin 4 → ℤ := fun p => cellOf ℓ (tsupport p.2)
  let τ : (Fin 4 → ℤ) → Bool := fun n => decide (∃ p ∈ a ++ b, c p = n)
  have τo : ∀ p ∈ a ++ b, τ (c p) = true := fun p hp => decide_eq_true ⟨p, hp, rfl⟩
  have mem : ∀ {p}, p ∈ a ++ (List.range k).map O ++ b → p ∈ a ++ b ∨ ∃ i, p = O i := fun {p} hp => by
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact Or.inl (List.mem_append_left _ hp)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp; exact Or.inr ⟨i, rfl⟩
    · exact Or.inl (List.mem_append_right _ hp)
  have e0 := fun t => (ep t).1
  have A0 := fun t => factor_pos C (e0 t)
  have X0 := mul_pos (A0 false) hN
  have key : InCells ℓ (fun n => κ (τ n)) c (a ++ (List.range k).map O ++ b) := by
    refine ⟨?_,fun _ _ => ep _,?_,?_⟩
    · intro p hp
      show p.1 ∈ (κ (τ (c p))).labels
      rcases mem hp with hp | ⟨i, rfl⟩
      · rw [τo p hp]; exact a1 p hp
      · cases τ (c (O i))
        · exact b1 i
        · exact sub (b1 i)
    · intro p hp
      show tsupport p.2 ⊆ Cell ℓ (κ (τ (c p))).ε (c p)
      rcases mem hp with hp | ⟨i, rfl⟩
      · rw [τo p hp]; exact sub_cellOf hℓ (e0 true) (a2 p hp)
      · have := sub_cellOf hℓ (e0 false) (b2 i)
        cases τ (c (O i))
        · exact this
        · exact fun x hx μ => by have := this hx μ; constructor <;> linarith [this.1, this.2]
    · show (a ++ (List.range k).map O ++ b).Pairwise fun p q => c p = c q → Sep (κ (τ (c p))).ε p q
      rw [List.pairwise_append, List.pairwise_append] at s1 ⊢
      have oa : ∀ p ∈ a, τ (c p) = true := fun p hp => τo p (List.mem_append_left _ hp)
      have ob : ∀ p ∈ b, τ (c p) = true := fun p hp => τo p (List.mem_append_right _ hp)
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact s1.1.1.imp_of_mem fun {p q} hp _ hpq _ => by rw [oa p hp]; exact hpq
      · refine s2.imp fun {p q} hpq _ x hx y hy => (hpq x hx y hy).trans' ?_
        cases τ (c p)
        · exact le_rfl
        · exact eps
      · exact fun p hp q hq _ => by rw [oa p hp]; exact s1.1.2.2 p hp q hq
      · exact s1.2.1.imp_of_mem fun {p q} hp _ hpq _ => by rw [ob p hp]; exact hpq
      · exact fun p hp q hq e => by rw [e, ob q hq]; exact s1.2.2 p hp q hq
  let f : V × Test → ℝ := fun p => factor C (κ (τ (c p))) * size (C.r (κ (τ (c p))).labels) p.2
  refine (cells _ _ _ ho key).trans ((prod_count (f := f)
    (Q := max 1 (factor C (κ true) * B / (factor C (κ false) * N)))
    X0.le (le_max_left _ _) (fun p => τ (c p)) _
    (fun p _ => mul_nonneg (A0 _).le (size_nonneg _ _)) fun p hp => ?_).trans ?_)
  · have hs : size (C.r (κ (τ (c p))).labels) p.2 ≤ if τ (c p) then B else N := by
      rcases mem hp with hp | ⟨i,rfl⟩
      · rw [τo p hp]; exact a3 p hp
      · cases τ (c (O i))
        · exact b3 i
        · exact b4 i
    refine (mul_le_mul_of_nonneg_left hs (A0 _).le).trans ?_
    cases τ (c p)
    · exact le_rfl
    · have := mul_le_mul_of_nonneg_left
        (le_max_right 1 (factor C (κ true) * B / (factor C (κ false) * N))) X0.le
      rw [mul_div_cancel₀ _ X0.ne'] at this
      exact this
  · have l1 : (a ++ (List.range k).map O ++ b).length = (a ++ b).length + k := by simp; omega
    rw [l1]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) ?_) (pow_nonneg X0.le _)
    have l2 : ((List.range k).map O).countP (fun p => τ (c p)) ≤ (a ++ b).length * M := by
      rw [List.countP_map]
      have := count_div hM ((a ++ b).map fun p => -c p 3 - 1) k (fun i => τ (c (O i))) fun j hj => by
        obtain ⟨p, hp, e⟩ := of_decide_eq_true hj
        exact List.mem_map.2 ⟨p, hp, by rw [e]; exact b5 j⟩
      rwa [List.length_map] at this
    have l3 : a.countP (fun p => τ (c p)) ≤ a.length := List.countP_le_length
    have l4 : b.countP (fun p => τ (c p)) ≤ b.length := List.countP_le_length
    rw [List.countP_append, List.countP_append, List.length_append]
    rw [List.length_append] at l2
    omega

end Chain
end
end TargetReconstruction.Periodic

