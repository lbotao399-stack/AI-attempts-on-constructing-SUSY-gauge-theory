import FixedWords.PeriodBoard
import Board.Planes

/-! Use the size of each field on the planes chosen in Board.Planes. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes
open Board

theorem planes_bound {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (L : Basis P.R z D) (hT : SeamTranslation D) (hM : ManyFields D)
    {T : Type} [Finite T] {κ : T → Kind} {C : T → ℝ} {K : T → ℕ} {m : ℕ} (hm : 0 < m)
    (hcells : ∀ᶠ i in atTop, ∃ H : ℕ, P.tr.side i = 2 * H * (2 * m * D.a₀)) (h : Constants D (2 * m * D.a₀) κ C K)
    {τ : (Fin 4 → ℤ) → T} {w : Wd} (ho : Ordered w) {B : Mark → ℝ} (hB : ∀ p, 0 < B p)
    (h1 : ∀ p ∈ w, p.1 ∈ (κ (τ (cellOf (2 * m * D.a₀) (tsupport p.2)))).𝓥)
    (h2 : ∀ p ∈ w, tsupport p.2 ⊆ cell (2 * m * D.a₀) (κ (τ (cellOf (2 * m * D.a₀) (tsupport p.2)))).ε (cellOf (2 * m * D.a₀) (tsupport p.2)))
    (h3 : ∀ p ∈ w, ∀ j ≤ (κ (τ (cellOf (2 * m * D.a₀) (tsupport p.2)))).r, SchwartzMap.seminorm ℂ 0 j p.2 ≤ B p)
    (h4 : w.Pairwise fun p q => cellOf (2 * m * D.a₀) (tsupport p.2) = cellOf (2 * m * D.a₀) (tsupport q.2) →
      BoundsSplit.Sep (κ (τ (cellOf (2 * m * D.a₀) (tsupport p.2)))).ε p q) (s : Selection P.R) :
    ‖val s.S w‖ ≤ (w.map fun p => B p * (2 * (κ (τ (cellOf (2 * m * D.a₀) (tsupport p.2)))).A)).prod := by
  let c : Mark → ℂ := fun p => ((B p)⁻¹ : ℝ)
  have hc : ∀ p, c p ≠ 0 := fun p => Complex.ofReal_ne_zero.2 (inv_pos.2 (hB p)).ne'
  have ts : ∀ p, tsupport (scaleM c p).2 = tsupport p.2 := fun p => tsupport_scale (hc p) p.2
  have fits : Fits κ (2 * m * D.a₀) (fun p => cellOf (2 * m * D.a₀) (tsupport p.2)) τ (w.map (scaleM c)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; rw [ts]; exact h1 q hq
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; rw [ts]; exact h2 q hq
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; rw [ts]
      intro j hj
      show SchwartzMap.seminorm ℂ 0 j (c q • q.2) ≤ 1
      rw [map_smul_eq_mul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (hB q).le, inv_mul_le_one₀ (hB q)]
      exact h3 q hq j hj
    · rw [List.pairwise_map]
      refine h4.imp fun {p q} hpq => ?_
      beta_reduce
      unfold BoundsSplit.Sep at hpq ⊢
      rw [ts, ts]; exact hpq
  have key := period_bound L hT hM hm hcells h fits (timeOrdered_iff.2 (scale_ordered hc ho)) s
  rw [val_scale s hc ho, norm_mul, List.map_map] at key
  have e : ∀ v : Wd, (v.map B).prod * ‖(v.map c).prod‖ = 1 := fun v => by
    induction v with
    | nil => simp
    | cons p v ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hB p)).le]
      calc _ = (B p * (B p)⁻¹) * ((v.map B).prod * ‖(v.map c).prod‖) := by ring
        _ = 1 := by rw [ih, mul_inv_cancel₀ (hB p).ne', one_mul]
  have key := mul_le_mul_of_nonneg_left key (prod_nonneg' (w := w) fun p _ => (hB p).le)
  rw [← mul_assoc, e, one_mul, ← List.prod_map_mul] at key
  refine key.trans_eq (congrArg _ (List.map_congr_left fun p _ => ?_))
  rw [comp_apply]
  rw [ts]

end FixedWords

#print axioms FixedWords.planes_bound
