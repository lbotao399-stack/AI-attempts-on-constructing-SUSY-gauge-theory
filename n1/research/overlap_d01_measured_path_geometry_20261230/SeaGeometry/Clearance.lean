import SeaGeometry.Once
import SeaGeometry.Characterize

/-! Only the longer route needs to be shortest. Every touched site on the other route is far from its endpoint in the first route's coordinate system. -/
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

variable {w : Site n} {p : Walk x y} {q : Walk x z}
    {a : Walk x u} {b : Walk u v} {c : Walk v y}

theorem middle_shortest (h : Same p (.join a (.join b c))) (hp : shortest p) :
    shortest a ∧ shortest b ∧ shortest c := by
  have he : shortest (.join a (.join b c)) := h.size.symm.trans hp
  exact ⟨(parts he).1,parts (parts he).2⟩

theorem middle_distance (h : Same p (.join a (.join b c))) (hp : shortest p)
    {l : Link n} (hl : 0 < hits l b) (hw : touches l w) :
    taxi w y = taxi w v + steps c ∧
    steps c ≤ taxi w y ∧ taxi w y ≤ steps b + steps c := by
  have hw' := along hl hw
  have ec := (middle_shortest h hp).2.2
  have ebc : shortest (.join b c) :=
    (parts (show shortest (.join a (.join b c)) from h.size.symm.trans hp)).2
  unfold shortest at ec ebc
  rw [steps] at ebc
  have h₁ := taxi_triangle u w y
  have h₂ := taxi_triangle w v y
  omega

theorem other_route (hp : shortest p) (h : steps q ≤ steps p)
    (hw : taxi x w + taxi w z ≤ steps q) :
    taxi y z ≤ 2*taxi y w := by
  have h₁ := taxi_triangle x w y
  have h₂ := taxi_triangle y w z
  rw [taxi_flip w y] at h₁
  unfold shortest at hp
  omega

theorem separated {R : ℕ} (h : Same p (.join a (.join b c))) (hp : shortest p)
    (hq : steps q ≤ steps p) (hd : 2*(steps b + steps c) ≤ R) (hf : ¬tube R y z)
    {l : Link n} (hl : 0 < hits l b) : hits l q = 0 := by
  by_contra hn
  have hu : touches l l.1 := Or.inl rfl
  have hw := (middle_distance h hp hl hu).2.2
  rw [taxi_flip] at hw
  have e := other_route hp hq (along (Nat.pos_of_ne_zero hn) hu)
  exact hf (tube_of_taxi (by omega))

theorem long_enough {R : ℕ} (hq : steps q ≤ steps p) (hf : ¬tube R y z) :
    R < 2*steps p := by
  have hu := path_length p
  have hv := path_length q
  have h := taxi_triangle y x z
  rw [taxi_flip y x] at h
  by_contra hn
  exact hf (tube_of_taxi (by omega))

#print axioms XuGap.SeaGeometry.middle_shortest
#print axioms XuGap.SeaGeometry.middle_distance
#print axioms XuGap.SeaGeometry.other_route
#print axioms XuGap.SeaGeometry.separated
#print axioms XuGap.SeaGeometry.long_enough

end XuGap.SeaGeometry
