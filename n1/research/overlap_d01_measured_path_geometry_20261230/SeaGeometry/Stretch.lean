import SeaGeometry.Clearance

/-! A contiguous traversal of the original product with isolated gauge variables, for either order of the endpoint pair. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} [NeZero n]
variable {x y z u v : Site n}

structure Isolated (D : ℕ) (p : Walk x y) (q : Walk x z)
    (a : Walk x u) (b : Walk u v) (c : Walk v y) : Prop where
  factor : Same p (.join a (.join b c))
  length : steps b = D
  offset : steps c = D
  lift : monotone b
  once : ∀ l, 0 < hits l b →
    hits l a = 0 ∧ hits l b = 1 ∧ hits l c = 0 ∧ hits l q = 0
  away : ∀ l, 0 < hits l b → ∀ w, touches l w →
    D ≤ taxi w y ∧ taxi w y ≤ 2*D ∧ 2*D < taxi w z

theorem isolate {p : Walk x y} {q : Walk x z} {D : ℕ}
    (hp : shortest p) (hq : steps q ≤ steps p) (hf : ¬tube (4*D) y z) :
    ∃ u v, ∃ a : Walk x u, ∃ b : Walk u v, ∃ c : Walk v y, Isolated D p q a b c := by
  have h := long_enough hq hf
  obtain ⟨u',v',a,b,c,hb,hc,he⟩ := interval p D D (by omega)
  refine ⟨u',v',a,b,c,he,hb,hc,shortest_monotone (middle_shortest he hp).2.1,?_,?_⟩
  · intro l hl
    obtain ⟨ha,hm,ht,_⟩ := one_middle he hp hl
    exact ⟨ha,hm,ht,separated he hp hq (by omega) hf hl⟩
  · intro l hl w hw
    obtain ⟨_,h₁,h₂⟩ := middle_distance he hp hl hw
    have hy := taxi_triangle y w z
    rw [taxi_flip y w] at hy
    have hd : 4*D < taxi y z := lt_of_not_ge (fun hr => hf (tube_of_taxi hr))
    omega

def traversal (D : ℕ) (p : Walk x y) (q : Walk x z) : Prop :=
  ∃ u v, ∃ a : Walk x u, ∃ b : Walk u v, ∃ c : Walk v y, Isolated D p q a b c

theorem either_order {p : Walk x y} {q : Walk x z} {D R : ℕ}
    (hp : shortest p) (hq : shortest q) (hr : 4*D ≤ R) (hf : ¬tube R y z) :
    traversal D p q ∨ traversal D q p := by
  have h : ¬tube (4*D) y z := fun e => hf (fun μ => (e μ).trans hr)
  rcases le_total (steps q) (steps p) with hle|hle
  · exact Or.inl (isolate hp hle h)
  · exact Or.inr (isolate hq hle (mt tube_flip.mp h))

variable {p : Walk x y} {q : Walk x z} {a : Walk x u} {b : Walk u v} {c : Walk v y}
  {D : ℕ}

theorem coordinate_avoidance (h : Isolated D p q a b c)
    {l : Link n} (hl : 0 < hits l b) {w : Site n} (hw : touches l w)
    {m : ℕ} (hm : 4*m < D) : ¬tube m w y ∧ ¬tube m w z := by
  have hw' := h.away l hl w hw
  constructor <;> intro ht <;> have := taxi_max ht <;> omega

theorem unchanged_exterior (h : Isolated D p q a b c) {U V : Config n}
    (ho : ∀ l, hits l b = 0 → U l = V l) :
    readPath U p = readPath V a * (readPath U b * readPath V c) ∧
    readPath U q = readPath V q := by
  have H (l : Link n) := h.once l
  have ha : readPath U a = readPath V a := by
    apply unchanged
    intro l hl
    exact ho l (Nat.eq_zero_of_not_pos fun hb => (H l hb).1.not_gt hl)
  have hc : readPath U c = readPath V c := by
    apply unchanged
    intro l hl
    exact ho l (Nat.eq_zero_of_not_pos fun hb => (H l hb).2.2.1.not_gt hl)
  refine ⟨?_,unchanged q fun l hl =>
    ho l (Nat.eq_zero_of_not_pos fun hb => (H l hb).2.2.2.not_gt hl)⟩
  rw [h.factor.product U,readPath,readPath,ha,hc]

#print axioms XuGap.SeaGeometry.Isolated
#print axioms XuGap.SeaGeometry.isolate
#print axioms XuGap.SeaGeometry.traversal
#print axioms XuGap.SeaGeometry.either_order
#print axioms XuGap.SeaGeometry.coordinate_avoidance
#print axioms XuGap.SeaGeometry.unchanged_exterior

end XuGap.SeaGeometry
