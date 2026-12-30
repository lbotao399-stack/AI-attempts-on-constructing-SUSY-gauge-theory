import StripBound.Witnesses

/-! Strict time order under translation, reflection and concatenation. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
def After (a : ℝ) (w : Word) := ∀ p ∈ w, ∀ x ∈ tsupport p.2, a < x 0

def Before (a : ℝ) (w : Word) := ∀ p ∈ w, ∀ x ∈ tsupport p.2, x 0 < a

theorem compact_shift (h : HasCompactSupport f) (y : E4) : HasCompactSupport (shiftT y f) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (h.isCompact.image (continuous_id.add (continuous_const (y := y))))
  exact fun x hx => ⟨x-y,shiftT_supp (subset_tsupport _ hx),sub_add_cancel _ _⟩

theorem compact_flip (h : HasCompactSupport f) (μ : Fin 4) : HasCompactSupport (reflT μ f) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (h.isCompact.image (BoundsSplit.flip μ).continuous)
  exact fun x hx => ⟨_,reflT_supp (subset_tsupport _ hx),BoundsSplit.flip_flip μ x⟩

theorem move_order (hw : Ordered w) (y : E4) : Ordered (move y w) := by
  refine ⟨?_,List.pairwise_map.mpr (hw.2.imp ?_)⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact compact_shift (hw.1 q hq) y
  · intro p q hpq x hx z hz
    have h := hpq _ (shiftT_supp hx) _ (shiftT_supp hz)
    simpa only [PiLp.sub_apply,sub_lt_sub_iff_right] using h

theorem slide_order (hw : Ordered w) (t : ℝ) : Ordered (slide 0 t w) :=
  move_order hw _

theorem reflect_order (hw : Ordered w) (θ : Fin 4 → Label → Label) : Ordered (reflW θ 0 w) := by
  refine ⟨?_,List.pairwise_reverse.mpr (List.pairwise_map.mpr (hw.2.imp ?_))⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
    exact compact_flip (hw.1 q hq) _
  · intro p q hpq x hx z hz
    have h := hpq _ (reflT_supp hz) _ (reflT_supp hx)
    simpa only [flip_apply,ite_true,neg_lt_neg_iff] using h

theorem join_order (hu : Ordered u) (hv : Ordered v)
    (h : ∀ p ∈ u, ∀ q ∈ v, ∀ x ∈ tsupport p.2, ∀ y ∈ tsupport q.2, x 0 < y 0) :
    Ordered (u ++ v) :=
  ⟨fun p hp => (List.mem_append.mp hp).elim (hu.1 p) (hv.1 p),
   List.pairwise_append.mpr ⟨hu.2,hv.2,h⟩⟩

theorem Before.join (h : Before a u) (g : After a v) (hu : Ordered u) (hv : Ordered v) :
    Ordered (u ++ v) :=
  join_order hu hv fun p hp q hq _ hx _ hy => (h p hp _ hx).trans (g q hq _ hy)

theorem After.mirror (h : After 0 w) (θ : Fin 4 → Label → Label) : Before 0 (reflW θ 0 w) := by
  intro p hp x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
  have z := h q hq _ (reflT_supp hx)
  simpa only [flip_apply,ite_true,neg_pos] using z

theorem bridge_order (hu : Positive u) (hv : Positive v) (o : Ops) :
    Ordered (bra o u ++ v) :=
  (After.mirror hu.2 _).join hv.2 (reflect_order hu.1 _) hv.1

theorem after_move (hw : After 0 w) (y : E4) : After (y 0) (move y w) := by
  intro p hp x hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  have z := hw q hq _ (shiftT_supp hx)
  simpa only [PiLp.sub_apply,sub_pos] using z

theorem move_positive (hw : Positive w) (hy : 0 ≤ y 0) : Positive (move y w) :=
  ⟨move_order hw.1 _,fun p hp x hx => hy.trans_lt (after_move hw.2 _ p hp x hx)⟩

theorem slide_positive (hw : Positive w) (h : 0 ≤ t) : Positive (slide 0 t w) :=
  move_positive hw (by simpa only [component,ite_true] using h : 0 ≤ axis 0 t 0)

#print axioms StripBound.After
#print axioms StripBound.Before
#print axioms StripBound.compact_shift
#print axioms StripBound.compact_flip
#print axioms StripBound.move_order
#print axioms StripBound.slide_order
#print axioms StripBound.reflect_order
#print axioms StripBound.join_order
#print axioms StripBound.Before.join
#print axioms StripBound.After.mirror
#print axioms StripBound.bridge_order
#print axioms StripBound.after_move
#print axioms StripBound.move_positive
#print axioms StripBound.slide_positive

end StripBound
end
