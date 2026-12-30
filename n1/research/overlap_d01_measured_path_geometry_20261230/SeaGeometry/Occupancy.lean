import SeaGeometry.Boxes

/-! Multiplicity is counted at physical sites. In particular, several spin components at a site can share the same bound. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ} {ι : Type*} {I : Finset ι} {y : ι → Site n} {B : ℕ}

def occupancy (I : Finset ι) (y : ι → Site n) (B : ℕ) : Prop :=
  ∀ x : Site n, (I.filter fun i => y i = x).card ≤ B

theorem distinct_sites (h : Set.InjOn y I) : occupancy I y 1 := by
  intro x
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi',hxi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj',hxj⟩ := Finset.mem_filter.mp hj
  exact h hi' hj' (hxi.trans hxj.symm)

theorem distinct_slots {A : Type*} [Fintype A] {t : ι → A}
    (h : Set.InjOn (fun i => (y i,t i)) I) : occupancy I y (Fintype.card A) := by
  intro x
  let T := I.filter fun i => y i = x
  have hf : Function.Injective (fun i : T => t i.1) := by
    intro i j e
    obtain ⟨hi,hxi⟩ := Finset.mem_filter.mp i.2
    obtain ⟨hj,hxj⟩ := Finset.mem_filter.mp j.2
    exact Subtype.ext (h hi hj (Prod.ext (hxi.trans hxj.symm) e))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hf

theorem region_count (h : occupancy I y B) (S : Finset ι) (T : Finset (Site n))
    (hi : S ⊆ I) (hs : ∀ i ∈ S, y i ∈ T) : S.card ≤ T.card * B := by
  calc
    _ = ∑ x ∈ T, (S.filter fun i => y i = x).card :=
      Finset.card_eq_sum_card_fiberwise (f:=y) (fun _ h' => hs _ h')
    _ ≤ ∑ _x ∈ T, B := Finset.sum_le_sum fun x _ =>
      (Finset.card_le_card (show S.filter (fun i => y i = x) ⊆ I.filter (fun i => y i = x) from
        fun _ hj => Finset.mem_filter.mpr ((Finset.mem_filter.mp hj).imp_left (@hi _)))).trans (h x)
    _ = _ := by simp

theorem site_count (h : occupancy I y B) : I.card ≤ n^4 * B := by
  have hc : Fintype.card (Site n) = n^4 := by
    simp only [Site,Fintype.card_prod,Fintype.card_fin]
    ring
  simpa only [Finset.card_univ,hc] using
    region_count h I Finset.univ (Finset.Subset.refl I) (fun _ _ => Finset.mem_univ _)

theorem tube_count (h : occupancy I y B) (x : Site n) (R : ℕ) :
    (I.filter fun i => tube R x (y i)).card ≤ (2*R+1)^4 * B := by
  let T := Finset.univ.filter fun z : Site n => tube R x z
  have hT : T.card ≤ (2*R+1)^4 := box_card Finset.univ id (Set.injOn_id _) x R
  exact le_trans (region_count h _ T (Finset.filter_subset _ _) (fun _ hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩))
    (Nat.mul_le_mul_right _ hT)

#print axioms XuGap.SeaGeometry.occupancy
#print axioms XuGap.SeaGeometry.distinct_sites
#print axioms XuGap.SeaGeometry.distinct_slots
#print axioms XuGap.SeaGeometry.region_count
#print axioms XuGap.SeaGeometry.site_count
#print axioms XuGap.SeaGeometry.tube_count

end XuGap.SeaGeometry
