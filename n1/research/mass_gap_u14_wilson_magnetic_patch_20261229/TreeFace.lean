import WilsonPatch.TreeTime

/-!
# A triangular set of distinct oriented squares on the four-torus
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 coord advance)
open XuGap.ActualMicroscopicRowsU01 (retreat retreat_advance)
open XuGap.ActualU1WilsonFrameU01 (advance_retreat advance_coord_other)
variable {n : ℕ} [NeZero n]

abbrev Face (n : ℕ) := Site n × Fin 4 × Fin 4

def east (f : Face n) : Link n := (f.1,f.2.1)
def north (f : Face n) : Link n := (advance f.1 f.2.1,f.2.2)
def west (f : Face n) : Link n := (advance f.1 f.2.2,f.2.1)
def south (f : Face n) : Link n := (f.1,f.2.2)

def picked (p : Link n) : Face n :=
  let z := endpoint p
  let h := lead z
  let j := p.2
  (retreat (retreat z j) h, if h < j then (h,j) else (j,h))

structure TopCorner (p : Link n) (f : Face n) : Prop where
  orient : f.2.1 < f.2.2
  base₁ : Earlier p (east f)
  base₂ : Earlier p (south f)
  far : (north f = p ∧ Earlier p (west f)) ∨ (west f = p ∧ Earlier p (north f))

theorem top_in (z : Site n) (j : Fin 4) (q : incoming z j ∈ pivots n) :
    TopCorner (incoming z j) (picked (incoming z j)) := by
  obtain ⟨p,e⟩ := (chosen_in z j).mp q
  have a := step_down z j p
  have b := across_down z j p e
  have u : advance (retreat (retreat z j) (lead z)) j = retreat z (lead z) := by
    rw [back_comm,advance_retreat]
  have v := advance_retreat (retreat z j) (lead z)
  rw [picked,head_in]
  change TopCorner (incoming z j)
    (retreat (retreat z j) (lead z), if lead z < j then (lead z,j) else (j,lead z))
  split
  next c =>
    refine ⟨c,b,?_,.inl ⟨?_,?_⟩⟩
    · simpa only [south,incoming,back_comm z j (lead z),Earlier] using a
    · simp only [north,v];rfl
    · simp only [west,u]
      exact rooted _ _
  next c =>
    refine ⟨lt_of_le_of_ne (le_of_not_gt c) e.symm,?_,b,.inr ⟨?_,?_⟩⟩
    · simpa only [east,incoming,back_comm z j (lead z),Earlier] using a
    · simp only [west,v];rfl
    · simp only [north,u]
      exact rooted _ _

theorem top (p : Link n) (q : p ∈ pivots n) : TopCorner p (picked p) := by
  have h := top_in (endpoint p) p.2 (by rwa [in_head])
  rwa [in_head] at h

theorem corner_unique {p r : Link n} (a : p ∈ pivots n) (b : r ∈ pivots n)
    {f : Face n} (u : TopCorner p f) (v : TopCorner r f) : p = r := by
  rcases u.far with ⟨h,l⟩|⟨h,l⟩ <;> rcases v.far with ⟨k,m⟩|⟨k,m⟩
  · exact h.symm.trans k
  · rw [k] at l
    rw [h] at m
    exact (lt_asymm (l b) (m a)).elim
  · rw [k] at l
    rw [h] at m
    exact (lt_asymm (l b) (m a)).elim
  · exact h.symm.trans k

theorem unique_faces : Set.InjOn (picked (n:=n)) ↑(pivots n) := by
  intro p a r b h
  exact corner_unique a b (top p a) (h.symm ▸ top r b : TopCorner r (picked p))

#print axioms XuGap.MagneticGrid.WilsonPatch.Face
#print axioms XuGap.MagneticGrid.WilsonPatch.east
#print axioms XuGap.MagneticGrid.WilsonPatch.north
#print axioms XuGap.MagneticGrid.WilsonPatch.west
#print axioms XuGap.MagneticGrid.WilsonPatch.south
#print axioms XuGap.MagneticGrid.WilsonPatch.picked
#print axioms XuGap.MagneticGrid.WilsonPatch.TopCorner
#print axioms XuGap.MagneticGrid.WilsonPatch.top_in
#print axioms XuGap.MagneticGrid.WilsonPatch.top
#print axioms XuGap.MagneticGrid.WilsonPatch.corner_unique
#print axioms XuGap.MagneticGrid.WilsonPatch.unique_faces

end XuGap.MagneticGrid.WilsonPatch
