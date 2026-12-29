import XuGap.Sprint02UniformOffset

/-!
A single family of actual arrays is used for every prospective cut.
Only the proof range of the local comparison changes when restricting it.
The physical source, column choices, join and terminal age stay fixed.
-/

noncomputable section
namespace XuGap.Sprint02

open Filter Topology Transport

variable {G H X : ℕ → Type} {C E : Type} [∀ n, NormedAddCommGroup (G n)]
    [∀ n, NormedAddCommGroup (H n)] [∀ n, NormedAddCommGroup (X n)]
    [NormedAddCommGroup C] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : Transport X C} {d p ε a b A r k B : ℝ} {N L W : ℕ}

def Comparison.restrict (R : Comparison T G H W d p ε) {j : ℕ} (hj : j ≤ W) :
    Comparison T G H j d p ε where
  g := R.g
  h := R.h
  g₀ := R.g₀
  h₀ := R.h₀
  y := R.y
  S := R.S
  V := R.V
  K := R.K
  hd := R.hd
  hp := R.hp
  hε := R.hε
  init := R.init
  initMix := R.initMix
  stepG n hn := R.stepG n (hn.trans_le hj)
  stepH n hn := R.stepH n (hn.trans_le hj)
  linG n hn := R.linG n (hn.trans_le hj)
  linH n hn := R.linH n (hn.trans_le hj)
  linX n hn := R.linX n (hn.trans_le hj)
  bil n hn := R.bil n (hn.trans_le hj)
  growthG n hn := R.growthG n (hn.trans_le hj)
  growthH n hn := R.growthH n (hn.trans_le hj)
  localSingle n hn := R.localSingle n (hn.trans_le hj)
  localMix n hn := R.localMix n (hn.trans_le hj)

theorem same_history (R : Comparison T G H W d p ε)
    (h : T.Bounds R.birth N a b A) (s : Reserve a b A r (k*p))
    (hb : b ≤ 1) (hW : W ≤ N) (hB : 0 ≤ B)
    (hP : ∀ j ≤ W, ∀ x, ‖T.P j x‖ ≤ B * ‖x‖)
    (layers : ℕ → Layer L E) (D : Site → E)
    (hD : Summable (fun z => ‖D z‖)) (ho : ∀ z, D (-z) = -D z)
    (π₀ : ℕ → E →+ C) (hπ : ∀ j ≤ W, ∀ e, ‖π₀ j e‖ ≤ B * ‖e‖)
    (S : ∀ j, Set (evolve layers (discreteRow D hD) j).2.I)
    (cost : ∀ j ≤ W,
      let y := (evolve layers (discreteRow D hD) j).2
      ‖T.P j (R.y j) - π₀ j (y.short (S j))‖ + B * y.missing (S j) ≤
        p * ε * (4*d^2)^j) :
    ∀ j ≤ W, ‖T.bare R.birth N‖ ≤
      (B+1) * (p * ε * (4*d^2)^j) + 2*k * (p * r^j) := by
  intro j hj
  let y := (evolve layers (discreteRow D hD) j).2
  have hcut := (short_defect y (S j) (π₀ j) (hπ j hj) hB (T.P j (R.y j)) le_rfl).trans
    (cost j hj)
  rw [show 2*k * (p * r^j) = 2*(k*p)*r^j by ring]
  exact readback_budget (R.restrict hj) h s hb (hj.trans hW) hB (hP j hj)
    layers _ (odd_total D hD ho) (π₀ j) hcut

/-- A finite tolerance result. No limit exchange and no hypothesis on
the sign of an individual born or regenerated read. -/
theorem one_tolerance {δ : ℝ} {m : ℕ} (R : Comparison T G H W d p ε)
    (h : T.Bounds R.birth N a b A) (s : Reserve a b A r (k*p))
    (hb : b ≤ 1) (hW : W ≤ N) (hB : 0 ≤ B) (hk : 0 ≤ k)
    (hP : ∀ j ≤ W, ∀ x, ‖T.P j x‖ ≤ B * ‖x‖)
    (layers : ℕ → Layer L E) (D : Site → E)
    (hD : Summable (fun z => ‖D z‖)) (ho : ∀ z, D (-z) = -D z)
    (π₀ : ℕ → E →+ C) (hπ : ∀ j ≤ W, ∀ e, ‖π₀ j e‖ ≤ B * ‖e‖)
    (S : ∀ j, Set (evolve layers (discreteRow D hD) j).2.I)
    (cost : ∀ j ≤ W,
      let y := (evolve layers (discreteRow D hD) j).2
      ‖T.P j (R.y j) - π₀ j (y.short (S j))‖ + B * y.missing (S j) ≤
        p * ε * (4*d^2)^j)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hm : (4*d^2) * r^m ≤ 1)
    (hlate : p * r^W ≤ δ) (hearly : (4*d^2) * (ε * p^(m+1)) ≤ δ^(m+1)) :
    ‖T.bare R.birth N‖ ≤ (B + 1 + 2*k) * δ := by
  have hd := R.hd
  obtain ⟨j,hj,hx,hy⟩ := moving_cut (show 1 ≤ 4*d^2 by nlinarith) R.hp R.hε
    s.hr hδ hδ1 hm hlate hearly
  rw [add_mul]
  exact (same_history R h s hb hW hB hP layers D hD ho π₀ hπ S cost j hj).trans
    (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity))
      (mul_le_mul_of_nonneg_left hy (by positivity)))

end XuGap.Sprint02

#print axioms XuGap.Sprint02.same_history
#print axioms XuGap.Sprint02.one_tolerance
