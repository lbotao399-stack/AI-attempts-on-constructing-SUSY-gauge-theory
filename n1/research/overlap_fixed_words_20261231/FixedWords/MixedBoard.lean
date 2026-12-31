import FixedWords.PlanesBoard
import Board.Mixed

/-! Two types of fields on the same grid. Specialization of Board.Mixed.mixed_le. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes
open Board

theorem mixed_bound {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (L : Basis P.R z D) (hT : SeamTranslation D) (hMF : ManyFields D)
    {κ : Bool → Kind} {C : Bool → ℝ} {K : Bool → ℕ} {m : ℕ} (hm : 0 < m)
    (hcells : ∀ᶠ i in atTop, ∃ H : ℕ, P.tr.side i = 2 * H * (2 * m * D.a₀)) (h : Constants D (2 * m * D.a₀) κ C K)
    (sub : (κ false).𝓥 ⊆ (κ true).𝓥) (eps : (κ true).ε ≤ (κ false).ε)
    {a b : Wd} {O : ℕ → Mark} {k M : ℕ} (hM : 0 < M) (ho : Ordered (a ++ (List.range k).map O ++ b)) {N B : ℝ} (hN : 0 < N) (hB : 0 < B)
    (a1 : ∀ p ∈ a ++ b, p.1 ∈ (κ true).𝓥) (a2 : ∀ p ∈ a ++ b, ∃ n, tsupport p.2 ⊆ cell (2 * m * D.a₀) (κ true).ε n)
    (a3 : ∀ p ∈ a ++ b, ∀ j ≤ (κ true).r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B)
    (b1 : ∀ i, (O i).1 ∈ (κ false).𝓥) (b2 : ∀ i, ∃ n, tsupport (O i).2 ⊆ cell (2 * m * D.a₀) (κ false).ε n)
    (b3 : ∀ i, ∀ j ≤ (κ false).r, SchwartzMap.seminorm ℂ 0 j (O i).2 ≤ N) (b4 : ∀ i, ∀ j ≤ (κ true).r, SchwartzMap.seminorm ℂ 0 j (O i).2 ≤ B)
    (b5 : ∀ i : ℕ, cellOf (2 * m * D.a₀) (tsupport (O i).2) 0 = ((i / M : ℕ) : ℤ))
    (s1 : (a ++ (List.range k).map O ++ b).Pairwise (BoundsSplit.Sep (κ true).ε)) (s2 : ((List.range k).map O).Pairwise (BoundsSplit.Sep (κ false).ε))
    (s : Selection P.R) :
    ‖val s.S (a ++ (List.range k).map O ++ b)‖ ≤ (2 * (κ false).A * N) ^ ((a ++ b).length + k) *
      max 1 (2 * (κ true).A * B / (2 * (κ false).A * N)) ^ ((a ++ b).length + (a ++ b).length * M) := by
  classical
  set ℓ := 2 * m * D.a₀ with hℓd
  have hℓ : 0 < ℓ := by have := L.grid.pos; have : (0 : ℝ) < m := by exact_mod_cast hm
                        positivity
  let c : Mark → Fin 4 → ℤ := fun p => cellOf ℓ (tsupport p.2)
  let τ : (Fin 4 → ℤ) → Bool := fun n => decide (∃ p ∈ a ++ b, c p = n)
  have τo : ∀ p ∈ a ++ b, τ (c p) = true := fun p hp => decide_eq_true ⟨p, hp, rfl⟩
  have mem : ∀ {p}, p ∈ a ++ (List.range k).map O ++ b → p ∈ a ++ b ∨ ∃ i, p = O i := fun {p} hp => by
    rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact Or.inl (List.mem_append_left _ hp)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp; exact Or.inr ⟨i, rfl⟩
    · exact Or.inl (List.mem_append_right _ hp)
  have e0 := fun t => (h.eps t).1
  have A0 : ∀ t, 0 < (κ t).A := fun t => zero_lt_one.trans_le (h.one_le t)
  have X0 : 0 < 2 * (κ false).A * N := by have := A0 false; positivity
  have key := planes_bound L hT hMF hm hcells h (τ := τ) (B := fun p => if τ (c p) then B else N) ho (fun p => by beta_reduce; split <;> assumption)
    ?_ ?_ ?_ ?_ s
  · refine key.trans ((prod_count (Q := max 1 (2 * (κ true).A * B / (2 * (κ false).A * N))) X0.le (le_max_left _ _) (fun p => τ (c p)) _
      (fun p _ => ?_) fun p _ => ?_).trans ?_)
    · have := A0 (τ (c p)); split <;> positivity
    · show (if τ (c p) then B else N) * (2 * (κ (τ (c p))).A) ≤ if τ (c p) then _ else _
      cases τ (c p)
      · simp only [Bool.false_eq_true, if_false]; exact le_of_eq (by ring)
      · simp only [if_true]
        have := mul_le_mul_of_nonneg_left (le_max_right 1 (2 * (κ true).A * B / (2 * (κ false).A * N))) X0.le
        rw [mul_div_cancel₀ _ X0.ne'] at this
        linarith
    · have l1 : (a ++ (List.range k).map O ++ b).length = (a ++ b).length + k := by simp; omega
      rw [l1]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) ?_) (pow_nonneg X0.le _)
      have l2 : ((List.range k).map O).countP (fun p => τ (c p)) ≤ (a ++ b).length * M := by
        rw [List.countP_map]
        have := count_div hM ((a ++ b).map fun p => c p 0) k (fun i => τ (c (O i))) fun j hj => by
          obtain ⟨p, hp, e⟩ := of_decide_eq_true hj
          exact List.mem_map.2 ⟨p, hp, by rw [e]; exact b5 j⟩
        rwa [List.length_map] at this
      have l3 : a.countP (fun p => τ (c p)) ≤ a.length := List.countP_le_length
      have l4 : b.countP (fun p => τ (c p)) ≤ b.length := List.countP_le_length
      rw [List.countP_append, List.countP_append, List.length_append]
      rw [List.length_append] at l2
      omega
  · intro p hp
    show p.1 ∈ (κ (τ (c p))).𝓥
    rcases mem hp with hp | ⟨i, rfl⟩
    · rw [τo p hp]; exact a1 p hp
    · cases τ (c (O i))
      · exact b1 i
      · exact sub (b1 i)
  · intro p hp
    show tsupport p.2 ⊆ cell ℓ (κ (τ (c p))).ε (c p)
    rcases mem hp with hp | ⟨i, rfl⟩
    · rw [τo p hp]; exact sub_cellOf hℓ (e0 true) (a2 p hp)
    · have := sub_cellOf hℓ (e0 false) (b2 i)
      cases τ (c (O i))
      · exact this
      · exact fun x hx μ => by have := this hx μ; constructor <;> linarith [this.1, this.2]
  · intro p hp
    show ∀ j ≤ (κ (τ (c p))).r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ if τ (c p) then B else N
    rcases mem hp with hp | ⟨i, rfl⟩
    · rw [τo p hp]; exact a3 p hp
    · cases τ (c (O i))
      · exact b3 i
      · exact b4 i
  · show (a ++ (List.range k).map O ++ b).Pairwise fun p q => c p = c q → BoundsSplit.Sep (κ (τ (c p))).ε p q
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

end FixedWords

#print axioms FixedWords.mixed_bound
