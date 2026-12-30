import OsNeighborhood
import OsTrack

/-!
# Extend each development by increments in one translated chart
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
open unitInterval
variable {G K : Type} [Group G] [TopologicalSpace G] [Group K]
variable {f : G → K} {U : Set G}

theorem track_initial (D : Patch f U) (p : I → G) : Tracks f p (fun _ => 1) 0 := by
  intro t h
  have ht : t = 0 := le_antisymm h unitInterval.nonneg'
  exact Eventually.of_forall fun u hu => by
    have h' : u = 0 := le_antisymm hu unitInterval.nonneg'
    simp [ht, h', patch_id D]

theorem track_segment [IsTopologicalGroup G] (D : Patch f U) {p : I → G}
    (cp : Continuous p) {r s : I} {d : G} (seg : ∀ u ∈ Icc r s, d⁻¹ * p u ∈ U)
    (lo : ∃ a, a 0 = 1 ∧ Tracks f p a r) :
    ∃ a, a 0 = 1 ∧ Tracks f p a s := by
  obtain ⟨a,a0,track⟩ := lo
  let v := a r * (f (d⁻¹ * p r))⁻¹
  let b := fun t => v * f (d⁻¹ * p t)
  have eq : a r = b r := by simp [b,v,mul_assoc]
  refine ⟨fun u => if u ≤ r then a u else b u, (if_pos unitInterval.nonneg').trans a0,
    track_glue track ?_ eq⟩
  intro t ht
  filter_upwards [near_increment D cp t] with u hu _
  change v * _ = v * _ * _
  rw [mul_assoc v (f (d⁻¹ * p t)), patch_increment D d (p t) (p u) (seg _ ht) hu]

theorem develop_exists [IsTopologicalGroup G] (D : Patch f U) {p : I → G}
    (cp : Continuous p) : ∃ a, Develops f p a := by
  let C := fun t : I => {u : I | (p t)⁻¹ * p u ∈ U}
  have op : ∀ t, IsOpen (C t) := fun t =>
    D.opened.preimage (continuous_const.mul cp : Continuous (fun u => (p t)⁻¹ * p u))
  have cov : univ ⊆ ⋃ t, C t := fun t _ => mem_iUnion.mpr ⟨t, by simpa [C] using D.one⟩
  obtain ⟨t,t0,_,⟨N,last⟩,step⟩ := exists_monotone_Icc_subset_open_cover_unitInterval op cov
  have induction_n (n : ℕ) : ∃ a, a 0 = 1 ∧ Tracks f p a (t n) := by
    induction n with
    | zero =>
      rw [t0]
      exact ⟨_,rfl,track_initial D p⟩
    | succ n ih =>
      obtain ⟨j,w⟩ := step n
      exact track_segment D cp (d := p j) (fun _ h => w h) ih
  obtain ⟨a,a0,h⟩ := induction_n N
  rw [last N le_rfl] at h
  exact ⟨a,a0,fun s => (h s unitInterval.le_one').mono fun _ k => k unitInterval.le_one'⟩

#print axioms OsReflection.track_initial
#print axioms OsReflection.track_segment
#print axioms OsReflection.develop_exists
end OsReflection
