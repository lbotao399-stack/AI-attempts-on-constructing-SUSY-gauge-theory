import OccupiedCover.Graft
import RetainedPaths.WordCover

/-! Count the shared starting ball only once for the two native lists of each recorded label. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualFiniteSU2OverlapU01 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m] {x y : Site m} {b : ℕ}

def listSites (p : List (Site m)) := p.toFinset.image anchor

omit [NeZero m] in
theorem list_insert (x : Site m) (p : List (Site m)) :
    listSites (x::p) = insert (anchor x) (listSites p) := by
  simp [listSites]

theorem list_joins (x : Site m) (p : List (Site m))
    (h : (x::p).IsChain (fun u v => nativeSupDist (anchor u) (anchor v) ≤ b)) :
    joins (region b (listSites (x::p))) := by
  induction p generalizing x with
  | nil => simpa [region,listSites] using ball_joins b (anchor x)
  | cons y p ih =>
    obtain ⟨d,j⟩ := List.isChain_cons_cons.mp h
    rw [list_insert,region,Finset.biUnion_insert]
    apply (ball_joins b (anchor x)).union (ih y j) (distInBall _ _ _ d)
    exact inside _ _ (by simp [listSites])

def centers (x : Site m) (D : chains m) :=
  insert (anchor x) (listSites D.left ∪ listSites D.right)

theorem centers_card (x : Site m) (D : chains m) : (centers x D).card ≤ D.size := by
  have le (p : List (Site m)) : (listSites p).card ≤ p.length :=
    Finset.card_image_le.trans (List.toFinset_card_le p)
  have h := (Finset.card_insert_le (anchor x) (listSites D.left ∪ listSites D.right)).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add (le _) (le _))) _)
  unfold chains.size centers
  omega

theorem centers_joins {D : chains m} (h : D.joins b x) :
    joins (region b (centers x D)) := by
  have e : centers x D = listSites (x::D.left) ∪ listSites (x::D.right) := by
    ext i
    simp only [centers,list_insert,Finset.mem_insert,Finset.mem_union]
    tauto
  rw [e,region_union]
  exact (list_joins x _ h.1).union (list_joins x _ h.2)
    (inside b _ (show anchor x ∈ _ from by simp [listSites]))
    (inside b _ (by simp [listSites]))

theorem read_inside {D : chains m} (h : D.hits b x y) :
    anchor y ∈ region b (centers x D) := by
  rcases h with ⟨v,hv,e⟩|⟨v,hv,e⟩
  · exact ball_subset (show anchor v ∈ centers x D by
      rcases List.mem_cons.mp hv with rfl|t
      · simp [centers]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr t)))) e
  · exact ball_subset (show anchor v ∈ centers x D by
      rcases List.mem_cons.mp hv with rfl|t
      · simp [centers]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr t)))) e

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.listSites
#print axioms XuGap.OccupiedCover.list_insert
#print axioms XuGap.OccupiedCover.list_joins
#print axioms XuGap.OccupiedCover.centers
#print axioms XuGap.OccupiedCover.centers_card
#print axioms XuGap.OccupiedCover.centers_joins
#print axioms XuGap.OccupiedCover.read_inside
