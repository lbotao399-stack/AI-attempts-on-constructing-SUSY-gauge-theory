import FixedWords.Slabs
import Board.Leaf

/-! Chains of translated slabs in the reflection form, following Board.Leaf. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes ComplexConjugate
open Board

variable {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr}

theorem chain_bound (L : Basis P.R z D) (hT : SeamTranslation D) (hMF : ManyFields D)
    {m : ℕ} (hm : 0 < m) (hcells : ∀ᶠ i in atTop, ∃ H : ℕ, P.tr.side i = 2 * H * (2 * m * D.a₀))
    {M : ℕ} (hM : 0 < M) {e : ℝ} (hℓ : 2 * m * D.a₀ = 2 * M * e) (he : 0 < e) (he1 : e ≤ 1)
    {κ₁ : Kind} (hκ : κ₁.ε = e / 4) {C₁ : ℝ} {K₁ : ℕ} (h₁ : Constants D (2 * m * D.a₀) (fun _ : Unit => κ₁) (fun _ => C₁) fun _ => K₁)
    {W : Label} (hW : W ∈ κ₁.𝓥) {g : Test} {b : E4} (hg : ∀ x ∈ tsupport g, ∀ μ, |x μ - b μ| ≤ e / 4) (hb : b 0 = 0)
    (hc : HasCompactSupport g) (hne : (tsupport g).Nonempty) {N : ℝ} (hN : 0 < N) (hgN : ∀ j ≤ κ₁.r, SchwartzMap.seminorm ℂ 0 j g ≤ N)
    (s : Selection P.R) {G : Points} {o : Ops} (h : PointClauses s.S G o) (ht : TranslationClause G) (hA : D.θ 0 W - o.star W ∈ null G)
    (u v : Wd) (huv : Ordered (u ++ v)) (hu : ∀ p ∈ u, ∀ x ∈ tsupport p.2, x 0 < 0) (hv : ∀ p ∈ v, ∀ x ∈ tsupport p.2, 0 < x 0) :
    Bd (2 * κ₁.A * N) fun k => val s.S (u ++ slabs e W (o.star W) g k ++ later (2 * k * e) v) := by
  have h1 := chain_refine s (X := 2 * κ₁.A * N) (W := W) (W' := D.θ 0 W) L.conventions.span he hg hb hc (ρ := e / (8 * ((u ++ v).length + 1)))
    (by positivity) (u ++ v).length (fun u' v' hn o' hu' hv' l1 l2 =>
      slabs_bound L hT hMF hm hcells hM hℓ he he1 hκ h₁ hW (h₁.theta () 0 W hW) hg hb hc hne hN hgN s h ht o' hu' hv' l1 (by rwa [hn])) rfl huv hu hv
  obtain ⟨B, hB⟩ := h1
  refine ⟨B, fun k => ?_⟩
  obtain ⟨δ, h0, hgap⟩ := exists_gap huv
  have ord : Ordered (u ++ slabs e W (D.θ 0 W) g k ++ later (2 * k * e) v) :=
    (chain_gap he hg hb (min_le_left _ _) (hgap.mono (min_le_right (e / 4) δ)) hu hv k).ordered (lt_min (by linarith) h0) fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · rcases List.mem_append.1 hp with hp | hp
        · exact huv.1 p (List.mem_append_left _ hp)
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hp; exact slab_compact hc j
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp; exact compact_shift (huv.1 r (List.mem_append_right _ hr)) _
  have rfl' : ∀ w : Wd, Same G w w := fun w => List.forall₂_same.2 fun p _ => ⟨rfl, by rw [sub_self]; exact zero_mem _⟩
  have same : Same G (slabs e W (D.θ 0 W) g k) (slabs e W (o.star W) g k) := by
    unfold Same slabs
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun j _ => ?_
    unfold slab
    by_cases hj : Even j
    · rw [if_pos hj, if_pos hj]; exact ⟨rfl, hA⟩
    · rw [if_neg hj, if_neg hj]; exact ⟨rfl, by rw [sub_self]; exact zero_mem _⟩
  beta_reduce
  rw [(val_same s h (List.rel_append (List.rel_append (rfl' u) same) (rfl' _)) ord).2]
  exact hB k

end FixedWords

#print axioms FixedWords.chain_bound
