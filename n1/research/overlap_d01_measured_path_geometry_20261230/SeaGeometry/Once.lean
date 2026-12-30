import SeaGeometry.Bonds
import SeaGeometry.Slice

/-! A shortest walk uses each unoriented physical link at most once. Its complementary transports ignore every selected variable. -/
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

theorem no_repeat {p : Walk x y} (hp : shortest p) (l : Link n) : hits l p ≤ 1 := by
  induction p with
  | idle => simp [hits]
  | edge a μ => rw [hits]; split <;> simp
  | @rev a b p ih =>
    unfold shortest at hp
    rw [steps,taxi_flip] at hp
    exact ih hp
  | @join a b c p q ih jh =>
    have h := ih (parts hp).1
    have k := jh (parts hp).2
    have hv := via_link a c l
    unfold shortest at hp
    rw [steps] at hp
    rw [hits]
    by_cases ha : 0 < hits l p
    · by_cases hc : 0 < hits l q
      · have hu := hit_length ha
        have hw := hit_length hc
        omega
      · omega
    · omega

theorem along {p : Walk x y} {l : Link n} (hl : 0 < hits l p)
    (hv : touches l v) : taxi x v + taxi v y ≤ steps p := by
  induction p with
  | idle => simp [hits] at hl
  | edge a μ =>
    by_cases he : (a,μ) = l
    · subst l
      rcases hv with rfl|rfl <;>
        simp [steps,headSite,taxi_self,taxi_step]
    · simp [hits,he] at hl
  | @rev a b p ih =>
    rw [steps,taxi_flip b v,taxi_flip v a,add_comm]
    exact ih hl
  | @join a b c p q ih jh =>
    rw [hits] at hl
    rw [steps]
    have h := path_length p
    have k := path_length q
    by_cases hl' : 0 < hits l p
    · have := ih hl'
      have := taxi_triangle v b c
      omega
    · have := jh (by omega)
      have := taxi_triangle a b v
      omega

theorem one_middle {p : Walk x y} {a : Walk x u} {b : Walk u v} {c : Walk v y}
    (h : Same p (.join a (.join b c))) (hp : shortest p)
    {l : Link n} (hl : 0 < hits l b) :
    hits l a = 0 ∧ hits l b = 1 ∧ hits l c = 0 ∧ hits l p = 1 := by
  have hm := no_repeat hp l
  have hc := h.count l
  simp only [hits] at hc
  omega

theorem outside {p : Walk x y} {a : Walk x u} {b : Walk u v} {c : Walk v y}
    (h : Same p (.join a (.join b c))) (hp : shortest p)
    {U V : Config n} (ho : ∀ l, hits l b = 0 → U l = V l) :
    readPath U a = readPath V a ∧ readPath U c = readPath V c := by
  constructor
  · apply unchanged
    intro l hl
    exact ho l (Nat.eq_zero_of_not_pos fun hb => (one_middle h hp hb).1.not_gt hl)
  · apply unchanged
    intro l hl
    exact ho l (Nat.eq_zero_of_not_pos fun hb => (one_middle h hp hb).2.2.1.not_gt hl)

#print axioms XuGap.SeaGeometry.no_repeat
#print axioms XuGap.SeaGeometry.along
#print axioms XuGap.SeaGeometry.one_middle
#print axioms XuGap.SeaGeometry.outside

end XuGap.SeaGeometry
