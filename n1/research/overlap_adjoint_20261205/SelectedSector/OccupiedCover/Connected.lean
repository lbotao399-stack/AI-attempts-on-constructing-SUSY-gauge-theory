import OccupiedCover.SeparatedLevels

/-! Gluing connected subsets and taking one complete ball halo preserve the nearest-neighbor rule. The trimming condition keeps only balls meeting the connected core. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n] {x y z : Site n} {a b : ℕ}

variable {s t u : Finset (Site n)}

theorem joins.union (hs : joins s) (ht : joins t) (hx : x ∈ s) (hy : x ∈ t) :
    joins (s ∪ t) := by
  intro P e
  have left := hs P fun i hi j hj => e i (Finset.mem_union_left _ hi) j (Finset.mem_union_left _ hj)
  have right := ht P fun i hi j hj => e i (Finset.mem_union_right _ hi) j (Finset.mem_union_right _ hj)
  have toX (i) (hi : i ∈ s ∪ t) : P i → P x := by
    rcases Finset.mem_union.mp hi with v|v
    · exact left i v x hx
    · exact right i v x hy
  intro i hi j hj g
  rcases Finset.mem_union.mp hj with v|v
  · exact left x hx j v (toX i hi g)
  · exact right x hy j v (toX i hi g)

theorem joins.hull (hs : joins s) (sub : s ⊆ t)
    (touch : ∀ x ∈ t, ∃ w ⊆ t, joins w ∧ x ∈ w ∧ ∃ y ∈ s, y ∈ w) :
    joins t := by
  intro P e i hi j hj g
  have r := hs P fun k hk l hl => e k (sub hk) l (sub hl)
  obtain ⟨v,uv,cv,iv,x,hx,mx⟩ := touch i hi
  obtain ⟨w,uw,cw,jw,y,hy,my⟩ := touch j hj
  exact cw P (fun k hk l hl => e k (uw hk) l (uw hl)) y my j jw
    (r x hx y hy (cv P (fun k hk l hl => e k (uv hk) l (uv hl)) i iv x mx g))

omit [NeZero n] in
theorem ball_subset (hx : x ∈ s) : actualSiteBall b x ⊆ region b s :=
  Finset.subset_biUnion_of_mem (actualSiteBall b) hx

theorem inside (b : ℕ) (s : Finset (Site n)) : s ⊆ region b s :=
  fun i hi => ball_subset hi (center b i)

theorem joins.region (hs : joins s) (b : ℕ) : joins (region b s) := by
  refine hs.hull (inside b s) ?_
  intro i hi
  obtain ⟨x,hx,e⟩ := Finset.mem_biUnion.mp hi
  exact ⟨_,ball_subset hx,ball_joins b x,e,x,hx,center b x⟩

theorem trim (hs : joins s) (h : s ⊆ region b t) :
    ∃ w ⊆ t, joins (region b w) ∧ s ⊆ region b w := by
  classical
  let good := fun x => ∃ y ∈ s, y ∈ actualSiteBall b x
  let w := t.filter good
  have a : s ⊆ region b w := by
    intro x hx
    obtain ⟨i,hi,r⟩ := Finset.mem_biUnion.mp (h hx)
    exact ball_subset (Finset.mem_filter.mpr ⟨hi,x,hx,r⟩) r
  refine ⟨w,Finset.filter_subset _ _,hs.hull a ?_,a⟩
  intro x hx
  obtain ⟨i,hi,r⟩ := Finset.mem_biUnion.mp hx
  exact ⟨_,ball_subset hi,ball_joins _ _,r,(Finset.mem_filter.mp hi).2⟩

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.joins.union
#print axioms XuGap.OccupiedCover.joins.hull
#print axioms XuGap.OccupiedCover.ball_subset
#print axioms XuGap.OccupiedCover.inside
#print axioms XuGap.OccupiedCover.joins.region
#print axioms XuGap.OccupiedCover.trim
