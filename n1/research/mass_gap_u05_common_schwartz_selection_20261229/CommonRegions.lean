import XuGap.CommonJet

/-!
# A countable cover of time ordered tuples

Each pair gets two rational cuts. Empty supports impose no constraints
on the opposite side of an empty pair. The argument works at arity
zero and does not require a common bounding ball for all tests.
-/

noncomputable section
open Set
namespace XuGap.CommonOS

variable {k : ℕ}

def Ordered (f : Fin k → Probe) : Prop :=
  (∀ i, HasCompactSupport (f i)) ∧
    ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x 0 < y 0

theorem pair_cuts {A B : Set Point} (ha : IsCompact A) (hb : IsCompact B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x 0 < y 0) :
    ∃ p : ℚ × ℚ, p.1 < p.2 ∧
      (∀ x ∈ A, x 0 ≤ p.1) ∧ ∀ y ∈ B, (p.2:ℝ) ≤ y 0 := by
  have hc : Continuous (fun x : Point => x 0) := by fun_prop
  rcases A.eq_empty_or_nonempty with hA|hA
  · rcases B.eq_empty_or_nonempty with hB|hB
    · exact ⟨(0,1),zero_lt_one,by simp [hA],by simp [hB]⟩
    obtain ⟨y,_,hy⟩ := hb.exists_isMinOn hB hc.continuousOn
    obtain ⟨s,hs⟩ := exists_rat_lt (y 0)
    exact ⟨(s-1,s),sub_lt_self _ one_pos,by simp [hA],fun _ hz => hs.le.trans (hy hz)⟩
  obtain ⟨x,hx,hx'⟩ := ha.exists_isMaxOn hA hc.continuousOn
  rcases B.eq_empty_or_nonempty with hB|hB
  · obtain ⟨r,hr⟩ := exists_rat_gt (x 0)
    exact ⟨(r,r+1),lt_add_one _,fun _ hz => (hx' hz).trans hr.le,by simp [hB]⟩
  obtain ⟨y,hy,hy'⟩ := hb.exists_isMinOn hB hc.continuousOn
  obtain ⟨r,hr,hry⟩ := exists_rat_btwn (h x hx y hy)
  obtain ⟨s,hrs,hs⟩ := exists_rat_btwn hry
  exact ⟨(r,s),Rat.cast_lt.mp hrs,fun _ hz => (hx' hz).trans hr.le,fun _ hz => hs.le.trans (hy' hz)⟩

abbrev Code (k : ℕ) := ℕ × (Fin k × Fin k → ℚ × ℚ)

abbrev Cell (k : ℕ) :=
  {p : Code k // ∀ t, (p.2 t).1 < (p.2 t).2}

def slab (p : Cell k) (i : Fin k) : Set Point :=
  (Metric.closedBall 0 (p.val.1:ℝ) ∩
    ⋂ j : Fin k, ⋂ _ : i < j, {x : Point | x 0 ≤ (p.val.2 (i,j)).1}) ∩
    ⋂ j : Fin k, ⋂ _ : j < i, {x : Point | ((p.val.2 (j,i)).2:ℝ) ≤ x 0}

theorem slab_compact (p : Cell k) (i : Fin k) : IsCompact (slab p i) := by
  have hc : Continuous (fun x : Point => x 0) := by fun_prop
  refine ((isCompact_closedBall _ _).inter_right ?_).inter_right ?_
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le hc continuous_const
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le continuous_const hc

theorem slab_bounds (p : Cell k) :
    ∃ ρ ε : ℝ, 0 < ε ∧ (∀ i, slab p i ⊆ Metric.closedBall 0 ρ) ∧
      ∀ i j, i < j → ∀ x ∈ slab p i, ∀ y ∈ slab p j, x 0 + ε ≤ y 0 := by
  let d := fun t => ((p.val.2 t).2:ℝ) - (p.val.2 t).1
  have hd (t) : 0 < d t := sub_pos.mpr (Rat.cast_lt.mpr (p.property t))
  refine ⟨p.val.1,?_⟩
  have hr (i) : slab p i ⊆ Metric.closedBall 0 (p.val.1:ℝ) := fun _ hx => hx.1.1
  rcases isEmpty_or_nonempty (Fin k × Fin k) with h0|h0
  · exact ⟨1,one_pos,hr,fun i j => (h0.false (i,j)).elim⟩
  obtain ⟨t,ht⟩ := Finite.exists_min d
  refine ⟨d t,hd t,hr,fun i j hij x hx y hy => ?_⟩
  have h₁ : x 0 ≤ (p.val.2 (i,j)).1 := mem_iInter.mp (mem_iInter.mp hx.1.2 j) hij
  have h₂ : ((p.val.2 (i,j)).2:ℝ) ≤ y 0 := mem_iInter.mp (mem_iInter.mp hy.2 i) hij
  have h₃ := ht (i,j)
  unfold d at h₃ ⊢
  linarith

theorem covered {f : Fin k → Probe} (h : Ordered f) :
    ∃ p : Cell k, ∀ i, tsupport (f i) ⊆ slab p i := by
  have hc (i) := (h.1 i).isCompact
  obtain ⟨ρ,hρ⟩ := (isCompact_iUnion hc).isBounded.subset_closedBall 0
  obtain ⟨n,hn⟩ := exists_nat_ge ρ
  have he (t : Fin k × Fin k) :
      ∃ r : ℚ × ℚ, r.1 < r.2 ∧ (t.1 < t.2 →
        (∀ x ∈ tsupport (f t.1), x 0 ≤ r.1) ∧
         ∀ y ∈ tsupport (f t.2), (r.2:ℝ) ≤ y 0) := by
    by_cases ht : t.1 < t.2
    · obtain ⟨r,hr,hr'⟩ := pair_cuts (hc _) (hc _) (h.2 _ _ ht)
      exact ⟨r,hr,fun _ => hr'⟩
    · exact ⟨(0,1),zero_lt_one,fun hb => (ht hb).elim⟩
  choose r hr hb using he
  refine ⟨⟨(n,r),hr⟩,fun i x hx => ⟨⟨?_,?_⟩,?_⟩⟩
  · exact Metric.closedBall_subset_closedBall hn (hρ (mem_iUnion.mpr ⟨i,hx⟩))
  · exact mem_iInter.mpr fun j => mem_iInter.mpr fun hij => (hb (i,j) hij).1 x hx
  · exact mem_iInter.mpr fun j => mem_iInter.mpr fun hji => (hb (j,i) hji).2 x hx

#print axioms XuGap.CommonOS.Ordered
#print axioms XuGap.CommonOS.pair_cuts
#print axioms XuGap.CommonOS.Code
#print axioms XuGap.CommonOS.Cell
#print axioms XuGap.CommonOS.slab
#print axioms XuGap.CommonOS.slab_compact
#print axioms XuGap.CommonOS.slab_bounds
#print axioms XuGap.CommonOS.covered

end XuGap.CommonOS
